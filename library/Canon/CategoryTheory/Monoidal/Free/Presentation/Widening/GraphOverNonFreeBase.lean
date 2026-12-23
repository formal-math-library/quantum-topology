import Canon.CategoryTheory.Monoidal.Free.Presentation
import Mathlib.Algebra.Group.TypeTags.Basic
import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.CategoryTheory.Monoidal.CoherenceLemmas
import Mathlib.CategoryTheory.Monoidal.CommMon_
import Mathlib.CategoryTheory.Monoidal.Discrete
import Mathlib.CategoryTheory.SingleObj
import Mathlib.Data.ZMod.Basic

open CategoryTheory MonoidalCategory Functor.LaxMonoidal

namespace GraphOverNonFreeBase

/-- The one-object category `B M` of a commutative monoid `M`.

See more: Carqueville–Runkel, Introductory lectures on topological quantum field theory, §3.2,
unnumbered (p. 24).
Catalogue: qt-def-free-symmetric-monoidal-category-on-a-graph-objects-and-morp. -/
def BM (M : Type) [CommMonoid M] : Type := SingleObj M

namespace BM

variable {M : Type} [CommMonoid M]

/-- `B M` is a category: composition `f ≫ g` is the product `g * f` in `M`.

See more: Carqueville–Runkel, Introductory lectures on topological quantum field theory, §3.2,
unnumbered (p. 24).
Catalogue: qt-def-free-symmetric-monoidal-category-on-a-graph-objects-and-morp. -/
instance : Category (BM M) := inferInstanceAs (Category (SingleObj M))

/-- The object of `B M`.

See more: Carqueville–Runkel, Introductory lectures on topological quantum field theory, §3.2,
unnumbered (p. 24).
Catalogue: qt-def-free-symmetric-monoidal-category-on-a-graph-objects-and-morp. -/
def pt : BM M := SingleObj.star M

/-- The morphism of `B M` named by an element of `M`.

See more: Carqueville–Runkel, Introductory lectures on topological quantum field theory, §3.2,
unnumbered (p. 24).
Catalogue: qt-def-free-symmetric-monoidal-category-on-a-graph-objects-and-morp. -/
def hom {X Y : BM M} (m : M) : X ⟶ Y := m

/-- The element of `M` that a morphism of `B M` is.

See more: Carqueville–Runkel, Introductory lectures on topological quantum field theory, §3.2,
unnumbered (p. 24).
Catalogue: qt-def-free-symmetric-monoidal-category-on-a-graph-objects-and-morp. -/
def elt {X Y : BM M} (f : X ⟶ Y) : M := f

/-- The morphism named by `m` is `m`.

See more: Carqueville–Runkel, Introductory lectures on topological quantum field theory, §3.2,
unnumbered (the one-object category `B M` built from `M`) (p. 24).
Catalogue: qt-def-free-symmetric-monoidal-category-on-a-graph-objects-and-morp. -/
@[simp]
lemma elt_hom {X Y : BM M} (m : M) : elt (hom m : X ⟶ Y) = m := rfl

/-- Composition in `B M` is the product in `M`, in the opposite order.

See more: Carqueville–Runkel, Introductory lectures on topological quantum field theory, §3.2,
unnumbered (the one-object category `B M` built from `M`) (p. 24).
Catalogue: qt-def-free-symmetric-monoidal-category-on-a-graph-objects-and-morp. -/
@[simp]
lemma elt_comp {X Y Z : BM M} (f : X ⟶ Y) (g : Y ⟶ Z) : elt (f ≫ g) = elt g * elt f := rfl

/-- The identity of `B M` is the unit of `M`.

See more: Carqueville–Runkel, Introductory lectures on topological quantum field theory, §3.2,
unnumbered (the one-object category `B M` built from `M`) (p. 24).
Catalogue: qt-def-free-symmetric-monoidal-category-on-a-graph-objects-and-morp. -/
@[simp]
lemma elt_id (X : BM M) : elt (𝟙 X) = 1 := rfl

/-- Two morphisms of `B M` with the same element are equal.

See more: Carqueville–Runkel, Introductory lectures on topological quantum field theory, §3.2,
unnumbered (the one-object category `B M` built from `M`) (p. 24).
Catalogue: qt-def-free-symmetric-monoidal-category-on-a-graph-objects-and-morp. -/
lemma hom_ext {X Y : BM M} {f g : X ⟶ Y} (h : elt f = elt g) : f = g := h

/-- The identity isomorphism between any two objects of `B M`.

See more: Carqueville–Runkel, Introductory lectures on topological quantum field theory, §3.2,
unnumbered (the one-object category `B M` built from `M`) (p. 24).
Catalogue: qt-def-free-symmetric-monoidal-category-on-a-graph-objects-and-morp. -/
def oneIso (X Y : BM M) : X ≅ Y where
  hom := hom 1
  inv := hom 1
  hom_inv_id := mul_one (1 : M)
  inv_hom_id := mul_one (1 : M)

/-- The forward map of `oneIso` is the unit of `M`.

See more: Carqueville–Runkel, Introductory lectures on topological quantum field theory, §3.2,
unnumbered (the one-object category `B M` built from `M`) (p. 24).
Catalogue: qt-def-free-symmetric-monoidal-category-on-a-graph-objects-and-morp. -/
@[simp]
lemma elt_oneIso_hom (X Y : BM M) : elt (oneIso X Y).hom = 1 := rfl

/-- `B M` is monoidal: the tensor product of morphisms is the product in `M`.

See more: Carqueville–Runkel, Introductory lectures on topological quantum field theory, §3.2,
unnumbered (the one-object category `B M` built from `M`) (p. 24).
Catalogue: qt-def-free-symmetric-monoidal-category-on-a-graph-objects-and-morp. -/
instance : MonoidalCategory (BM M) where
  tensorObj _ _ := pt
  whiskerLeft _ _ _ f := hom (elt f)
  whiskerRight f _ := hom (elt f)
  tensorHom f g := hom (elt f * elt g)
  tensorUnit := pt
  associator _ _ _ := oneIso _ _
  leftUnitor _ := oneIso _ _
  rightUnitor _ := oneIso _ _
  tensorHom_def _ _ := hom_ext (by simp [mul_comm])
  id_tensorHom_id _ _ := hom_ext (by simp)
  tensorHom_comp_tensorHom _ _ _ _ := hom_ext (by simp [mul_mul_mul_comm])
  whiskerLeft_id _ _ := hom_ext (by simp)
  id_whiskerRight _ _ := hom_ext (by simp)
  associator_naturality _ _ _ := hom_ext (by simp [mul_assoc])
  leftUnitor_naturality _ := hom_ext (by simp)
  rightUnitor_naturality _ := hom_ext (by simp)
  pentagon _ _ _ _ := hom_ext (by simp)
  triangle _ _ := hom_ext (by simp)

/-- Whiskering on the left leaves the element unchanged.

See more: Carqueville–Runkel, Introductory lectures on topological quantum field theory, §3.2,
unnumbered (the one-object category `B M` built from `M`) (p. 24).
Catalogue: qt-def-free-symmetric-monoidal-category-on-a-graph-objects-and-morp. -/
@[simp]
lemma elt_whiskerLeft (X : BM M) {Y Z : BM M} (f : Y ⟶ Z) : elt (X ◁ f) = elt f := rfl

/-- The tensor product of morphisms is the product in `M`.

See more: Carqueville–Runkel, Introductory lectures on topological quantum field theory, §3.2,
unnumbered (p. 24); this records how tensor products of morphisms in `B M` are computed.
Catalogue: qt-def-free-symmetric-monoidal-category-on-a-graph-objects-and-morp. -/
@[simp]
lemma elt_tensorHom {X Y Z W : BM M} (f : X ⟶ Y) (g : Z ⟶ W) :
    elt (f ⊗ₘ g) = elt f * elt g := rfl

/-- Whiskering on the right leaves the element unchanged.

See more: Carqueville–Runkel, Introductory lectures on topological quantum field theory, §3.2,
unnumbered (p. 24); here right whiskering in `B M` does not change the underlying element.
Catalogue: qt-def-free-symmetric-monoidal-category-on-a-graph-objects-and-morp. -/
@[simp]
lemma elt_whiskerRight {X Y : BM M} (f : X ⟶ Y) (Z : BM M) : elt (f ▷ Z) = elt f := rfl

/-- The associator is the unit of `M`.

See more: Carqueville–Runkel, Introductory lectures on topological quantum field theory, §3.2,
unnumbered (p. 24); the associator of `B M` is given by the element `1`.
Catalogue: qt-def-free-symmetric-monoidal-category-on-a-graph-objects-and-morp. -/
@[simp]
lemma elt_associator_hom (X Y Z : BM M) : elt (α_ X Y Z).hom = 1 := rfl

/-- The inverse associator is the unit of `M`.

See more: Carqueville–Runkel, Introductory lectures on topological quantum field theory, §3.2,
unnumbered (p. 24); the inverse associator of `B M` is given by the element `1`.
Catalogue: qt-def-free-symmetric-monoidal-category-on-a-graph-objects-and-morp. -/
@[simp]
lemma elt_associator_inv (X Y Z : BM M) : elt (α_ X Y Z).inv = 1 := rfl

/-- The left unitor is the unit of `M`.

See more: Carqueville–Runkel, Introductory lectures on topological quantum field theory, §3.2,
unnumbered (p. 24); the left unitor of `B M` is given by the element `1`.
Catalogue: qt-def-free-symmetric-monoidal-category-on-a-graph-objects-and-morp. -/
@[simp]
lemma elt_leftUnitor_hom (X : BM M) : elt (λ_ X).hom = 1 := rfl

/-- The right unitor is the unit of `M`.

See more: Carqueville–Runkel, Introductory lectures on topological quantum field theory, §3.2,
unnumbered (p. 24); the right unitor of `B M` is given by the element `1`.
Catalogue: qt-def-free-symmetric-monoidal-category-on-a-graph-objects-and-morp. -/
@[simp]
lemma elt_rightUnitor_hom (X : BM M) : elt (ρ_ X).hom = 1 := rfl

/-- `B M` is symmetric monoidal, with identity braiding (`M` is commutative).

See more: Carqueville–Runkel, Introductory lectures on topological quantum field theory, §3.2,
unnumbered (p. 24); the braiding is the isomorphism given by `1`, and all coherence axioms
reduce to equalities of elements of `M`.
Catalogue: qt-def-free-symmetric-monoidal-category-on-a-graph-objects-and-morp. -/
instance : SymmetricCategory (BM M) where
  braiding _ _ := oneIso _ _
  braiding_naturality_right _ _ _ _ := hom_ext (by simp)
  braiding_naturality_left _ _ := hom_ext (by simp)
  hexagon_forward _ _ _ := hom_ext (by simp)
  hexagon_reverse _ _ _ := hom_ext (by simp)
  symmetry _ _ := hom_ext (by simp)

/-- The braiding is the unit of `M`.

See more: Carqueville–Runkel, Introductory lectures on topological quantum field theory, §3.2,
unnumbered (p. 24); the braiding of `B M` is given by the element `1`.
Catalogue: qt-def-free-symmetric-monoidal-category-on-a-graph-objects-and-morp. -/
@[simp]
lemma elt_braiding_hom (X Y : BM M) : elt (β_ X Y).hom = 1 := rfl

end BM

/-- `B(ℤ/2)`: one object, the morphisms the residues mod `2`, composition and tensor product
both addition.

See more: Carqueville–Runkel, Introductory lectures on topological quantum field theory, §3.2,
unnumbered (p. 24).
Catalogue: qt-def-free-symmetric-monoidal-category-on-a-graph-objects-and-morp. -/
abbrev BZ2 : Type := BM (Multiplicative (ZMod 2))

/-- The generating morphism of `B(ℤ/2)`: the residue `1`.

See more: Carqueville–Runkel, Introductory lectures on topological quantum field theory, §3.2,
unnumbered (p. 24).
Catalogue: qt-def-free-symmetric-monoidal-category-on-a-graph-objects-and-morp. -/
abbrev genZ2 : (BM.pt : BZ2) ⟶ BM.pt := BM.hom (Multiplicative.ofAdd 1)

/-- Non-degeneracy of the base: the generating morphism of `B(ℤ/2)` is not the identity.

See more: Carqueville–Runkel, Introductory lectures on topological quantum field theory, §3.2,
unnumbered (p. 24).
Catalogue: qt-def-free-symmetric-monoidal-category-on-a-graph-objects-and-morp. -/
theorem genZ2_ne_id : genZ2 ≠ 𝟙 _ := fun h =>
  absurd (congrArg BM.elt h) (by decide)

/-- The identity symmetric monoidal functor.

See more: Carqueville–Runkel, Introductory lectures on topological quantum field theory, §3.2,
unnumbered (p. 24).
Catalogue: qt-def-free-symmetric-monoidal-category-on-a-graph-objects-and-morp. -/
def idSBF (D : Type*) [Category D] [MonoidalCategory D] [BraidedCategory D] :
    StrongBraidedFunctor D D :=
  ⟨{ toFunctor := 𝟭 D }, show IsIso (𝟙 _) from inferInstance,
    fun _ _ => show IsIso (𝟙 _) from inferInstance⟩

section Triv

variable (M N : Type) [CommMonoid M] [CommMonoid N]

/-- The functor `B M ⥤ B N` sending every morphism to the identity.

See more: Carqueville–Runkel, Introductory lectures on topological quantum field theory, §3.2,
unnumbered (p. 24).
Catalogue: qt-def-free-symmetric-monoidal-category-on-a-graph-objects-and-morp. -/
abbrev trivFun : BM M ⥤ BM N :=
  { obj := fun _ => BM.pt
    map := fun _ => 𝟙 _
    map_comp := fun _ _ => (Category.comp_id _).symm }

/-- `trivFun` is monoidal, with identity structure maps.

See more: Carqueville–Runkel, Introductory lectures on topological quantum field theory, §3.2,
unnumbered (p. 24).
Catalogue: qt-def-free-symmetric-monoidal-category-on-a-graph-objects-and-morp. -/
def trivCoreMonoidal : (trivFun M N).CoreMonoidal where
  εIso := BM.oneIso _ _
  μIso _ _ := BM.oneIso _ _
  μIso_hom_natural_left _ _ := BM.hom_ext (by simp)
  μIso_hom_natural_right _ _ := BM.hom_ext (by simp)
  associativity _ _ _ := BM.hom_ext (by simp)
  left_unitality _ := BM.hom_ext (by simp)
  right_unitality _ := BM.hom_ext (by simp)

/-- `trivFun` is braided (symmetric) monoidal.

See more: Carqueville–Runkel, Introductory lectures on topological quantum field theory, §3.2,
unnumbered (p. 24).
Catalogue: qt-def-free-symmetric-monoidal-category-on-a-graph-objects-and-morp. -/
instance : (trivFun M N).Braided :=
  { (trivCoreMonoidal M N).toMonoidal with braided := fun _ _ => rfl }

/-- The trivial symmetric monoidal functor `B M ⥤ B N`.

See more: Carqueville–Runkel, Introductory lectures on topological quantum field theory, §3.2,
unnumbered (p. 24).
Catalogue: qt-def-free-symmetric-monoidal-category-on-a-graph-objects-and-morp. -/
def trivSBF : StrongBraidedFunctor (BM M) (BM N) :=
  ⟨LaxBraidedFunctor.of (trivFun M N), show IsIso (BM.oneIso _ _).hom from inferInstance,
    fun _ _ => show IsIso (BM.oneIso _ _).hom from inferInstance⟩

end Triv

/-- There is no monoidal transformation from the identity of `B(ℤ/2)` to the trivial functor:
naturality at the generator would force it to be the identity.
See more: Carqueville–Runkel, Introductory lectures on topological quantum field theory, §3.2,
unnumbered (p. 24).
Catalogue: qt-def-free-symmetric-monoidal-category-on-a-graph-objects-and-morp. -/
theorem isEmpty_hom_idSBF_trivSBF :
    IsEmpty (idSBF BZ2 ⟶ trivSBF (Multiplicative (ZMod 2)) (Multiplicative (ZMod 2))) := by
  refine ⟨fun θ => ?_⟩
  have h := congrArg BM.elt ((StrongBraidedFunctor.toNatTrans θ).naturality genZ2)
  change BM.elt ((StrongBraidedFunctor.toNatTrans θ).app BM.pt) * Multiplicative.ofAdd 1 =
    1 * BM.elt ((StrongBraidedFunctor.toNatTrans θ).app BM.pt) at h
  rw [one_mul, mul_eq_left] at h
  exact absurd h (by decide)

/-- The source's assumption fails at `F₀ = B(ℤ/2)`: for no set `G₀` and no `ι` is `B(ℤ/2)` free
symmetric monoidal on `G₀` (tested against targets in the universes `(0, 0)`): the identity and
the trivial functor restrict along `ι` to isomorphic functors, but admit no transformation.
See more: Carqueville–Runkel, Introductory lectures on topological quantum field theory, §3.2,
unnumbered (p. 22).
Catalogue: qt-def-free-symmetric-monoidal-category-on-a-graph-objects-and-morp. -/
theorem not_isFreeSymmetricMonoidal_bZ2 {G₀ : Type*} (ι : Discrete G₀ ⥤ BZ2) :
    ¬ IsFreeSymmetricMonoidal.{_, 0, 0, 0, 0} G₀ BZ2 ι := fun h => by
  have := h.universal BZ2
  let R := StrongBraidedFunctor.restrict (C := BZ2) ι
  let α : R.obj (idSBF BZ2) ⟶
      R.obj (trivSBF (Multiplicative (ZMod 2)) (Multiplicative (ZMod 2))) :=
    Discrete.natTrans fun _ => BM.hom 1
  exact (isEmpty_hom_idSBF_trivSBF).false (R.preimage α)

section IdPrecomp

variable {F₁ : Type*} [Category F₁] [MonoidalCategory F₁] [SymmetricCategory F₁]
  {C : Type*} [Category C] [MonoidalCategory C] [SymmetricCategory C]

/-- A morphism between precomposites with `𝟭` is a morphism between the functors themselves.

See more: Carqueville–Runkel, Introductory lectures on topological quantum field theory, §3.2,
unnumbered (p. 24).
Catalogue: qt-def-free-symmetric-monoidal-category-on-a-graph-objects-and-morp. -/
def precompIdPreimage {Φ Ψ : StrongBraidedFunctor F₁ C}
    (θ : (StrongBraidedFunctor.precomp (𝟭 F₁)).obj Φ ⟶
      (StrongBraidedFunctor.precomp (𝟭 F₁)).obj Ψ) : Φ ⟶ Ψ := by
  let η : Φ.obj.toFunctor ⟶ Ψ.obj.toFunctor :=
    { app := fun X => (StrongBraidedFunctor.toNatTrans θ).app X
      naturality := fun _ _ f => (StrongBraidedFunctor.toNatTrans θ).naturality f }
  have : NatTrans.IsMonoidal η := by
    have hm := θ.hom.hom.isMonoidal
    constructor
    · have h : ε (𝟭 F₁ ⋙ Φ.obj.toFunctor) ≫ η.app _ = ε (𝟭 F₁ ⋙ Ψ.obj.toFunctor) := hm.unit
      simp only [Functor.LaxMonoidal.comp_ε, Functor.LaxMonoidal.id_ε] at h
      erw [Φ.obj.toFunctor.map_id, Ψ.obj.toFunctor.map_id, Category.comp_id,
        Category.comp_id] at h
      exact h
    · intro X Y
      have h : μ (𝟭 F₁ ⋙ Φ.obj.toFunctor) X Y ≫ η.app _ =
          (η.app X ⊗ₘ η.app Y) ≫ μ (𝟭 F₁ ⋙ Ψ.obj.toFunctor) X Y := hm.tensor X Y
      simp only [Functor.LaxMonoidal.comp_μ, Functor.LaxMonoidal.id_μ] at h
      erw [Φ.obj.toFunctor.map_id, Ψ.obj.toFunctor.map_id, Category.comp_id,
        Category.comp_id] at h
      exact h
  exact ObjectProperty.homMk (LaxBraidedFunctor.homMk η)

/-- Precomposition with `𝟭` sends `precompIdPreimage θ` back to `θ`.

See more: Carqueville–Runkel, Introductory lectures on topological quantum field theory, §3.2,
unnumbered (p. 24).
Catalogue: qt-def-free-symmetric-monoidal-category-on-a-graph-objects-and-morp. -/
lemma precomp_id_map_preimage {Φ Ψ : StrongBraidedFunctor F₁ C}
    (θ : (StrongBraidedFunctor.precomp (𝟭 F₁)).obj Φ ⟶
      (StrongBraidedFunctor.precomp (𝟭 F₁)).obj Ψ) :
    (StrongBraidedFunctor.precomp (𝟭 F₁)).map (precompIdPreimage θ) = θ := by
  ext; rfl

/-- Precomposition with `𝟭` is injective on morphisms.

See more: Carqueville–Runkel, Introductory lectures on topological quantum field theory, §3.2,
unnumbered (p. 24).
Catalogue: qt-def-free-symmetric-monoidal-category-on-a-graph-objects-and-morp. -/
lemma precomp_id_map_injective {Φ Ψ : StrongBraidedFunctor F₁ C} {θ θ' : Φ ⟶ Ψ}
    (h : (StrongBraidedFunctor.precomp (𝟭 F₁)).map θ =
      (StrongBraidedFunctor.precomp (𝟭 F₁)).map θ') : θ = θ' := by
  ext X
  have := congrArg (fun φ => (StrongBraidedFunctor.toNatTrans φ).app X) h
  exact this

/-- Precomposition with `𝟭` returns the functor, up to the identity components.

See more: Carqueville–Runkel, Introductory lectures on topological quantum field theory, §3.2,
unnumbered (p. 24).
Catalogue: qt-def-free-symmetric-monoidal-category-on-a-graph-objects-and-morp. -/
def precompIdIso (Φ : StrongBraidedFunctor F₁ C) :
    (StrongBraidedFunctor.precomp (𝟭 F₁)).obj Φ ≅ Φ :=
  ObjectProperty.isoMk _ <| LaxBraidedFunctor.isoOfComponents (fun X => Iso.refl _) (fun f => by
    dsimp [StrongBraidedFunctor.precomp]; simp) (by
    dsimp [StrongBraidedFunctor.precomp]
    erw [Functor.LaxMonoidal.comp_ε]
    simp) (fun X Y => by
    dsimp [StrongBraidedFunctor.precomp]
    erw [Functor.LaxMonoidal.comp_μ]
    simp)

end IdPrecomp

/-- The declaration holds at the base `F₀ = B(ℤ/2)`, which is free on no set: `B(ℤ/2)` is free
symmetric monoidal on the graph `(B(ℤ/2), ∅)` via `𝟭` (degenerate in the generating morphisms:
`G₁ = ∅`), for targets in the universes `(0, 0)`.
See more: Carqueville–Runkel, Introductory lectures on topological quantum field theory, §3.2,
unnumbered (p. 24).
Catalogue: qt-def-free-symmetric-monoidal-category-on-a-graph-objects-and-morp. -/
theorem isFreeSymmetricMonoidalOnGraph_bZ2 :
    IsFreeSymmetricMonoidalOnGraph.{0, 0, 0, 0, 0, 0, 0} (s := Empty.elim) (t := Empty.elim)
      (𝟭 BZ2) fun f => f.elim where
  universal C _ _ _ := by
    let R := StrongBraidedFunctor.graphRestrict (C := C) (s := Empty.elim) (t := Empty.elim)
      (𝟭 BZ2) fun f => f.elim
    have : R.Faithful := ⟨fun h => precomp_id_map_injective (congrArg GraphModel.Hom.nat h)⟩
    have : R.Full := ⟨fun θ => ⟨precompIdPreimage θ.nat, by
      apply GraphModel.Hom.ext; exact precomp_id_map_preimage θ.nat⟩⟩
    have : R.EssSurj := ⟨fun P => ⟨P.fn, ⟨
      { hom := ⟨(precompIdIso P.fn).hom, fun f => f.elim⟩
        inv := ⟨(precompIdIso P.fn).inv, fun f => f.elim⟩
        hom_inv_id := GraphModel.Hom.ext (precompIdIso P.fn).hom_inv_id
        inv_hom_id := GraphModel.Hom.ext (precompIdIso P.fn).inv_hom_id }⟩⟩⟩
    exact { }

section Unit

universe v' u'

variable {C : Type u'} [Category.{v'} C] [MonoidalCategory C]

/-- Endomorphisms of the unit act alike on the two sides of `λ_ (𝟙_ C)`.

See more: Carqueville–Runkel, Introductory lectures on topological quantum field theory, §3.2,
unnumbered (p. 24).
Catalogue: qt-def-free-symmetric-monoidal-category-on-a-graph-objects-and-morp. -/
lemma whiskerRight_leftUnitor (g : 𝟙_ C ⟶ 𝟙_ C) :
    g ▷ 𝟙_ C ≫ (λ_ (𝟙_ C)).hom = (λ_ (𝟙_ C)).hom ≫ g := by
  rw [unitors_equal, rightUnitor_naturality]

/-- The associativity constraint of `λ_ (𝟙_ C)` as a multiplication on `𝟙_ C`.

See more: Carqueville–Runkel, Introductory lectures on topological quantum field theory, §3.2,
unnumbered (p. 24).
Catalogue: qt-def-free-symmetric-monoidal-category-on-a-graph-objects-and-morp. -/
lemma leftUnitor_unit_assoc :
    (λ_ (𝟙_ C)).hom ▷ 𝟙_ C ≫ (λ_ (𝟙_ C)).hom ≫ 𝟙 _ =
      (α_ (𝟙_ C) (𝟙_ C) (𝟙_ C)).hom ≫ 𝟙_ C ◁ (λ_ (𝟙_ C)).hom ≫ (λ_ (𝟙_ C)).hom := by
  rw [Category.comp_id]
  monoidal_coherence

/-- The left unit law of `λ_ (𝟙_ C)` as a multiplication on `𝟙_ C`.

See more: Carqueville–Runkel, Introductory lectures on topological quantum field theory, §3.2,
unnumbered (p. 24).
Catalogue: qt-def-free-symmetric-monoidal-category-on-a-graph-objects-and-morp. -/
lemma leftUnitor_unit_left :
    (λ_ (𝟙_ C)).hom = 𝟙 (𝟙_ C) ▷ 𝟙_ C ≫ (λ_ (𝟙_ C)).hom ≫ 𝟙 _ := by
  simp

/-- The right unit law of `λ_ (𝟙_ C)` as a multiplication on `𝟙_ C`.

See more: Carqueville–Runkel, Introductory lectures on topological quantum field theory, §3.2,
unnumbered (p. 24).
Catalogue: qt-def-free-symmetric-monoidal-category-on-a-graph-objects-and-morp. -/
lemma leftUnitor_unit_right :
    (ρ_ (𝟙_ C)).hom = 𝟙_ C ◁ 𝟙 (𝟙_ C) ≫ (λ_ (𝟙_ C)).hom ≫ 𝟙 _ := by
  simp [unitors_equal]

/-- The braiding of `𝟙_ C` with itself is invisible after `λ_ (𝟙_ C)`.

See more: Carqueville–Runkel, Introductory lectures on topological quantum field theory, §3.2,
unnumbered (p. 24).
Catalogue: qt-def-free-symmetric-monoidal-category-on-a-graph-objects-and-morp. -/
lemma leftUnitor_unit_braiding [BraidedCategory C] :
    (λ_ (𝟙_ C)).hom ≫ 𝟙 _ = (β_ (𝟙_ C) (𝟙_ C)).hom ≫ (λ_ (𝟙_ C)).hom := by
  rw [Category.comp_id, braiding_leftUnitor, unitors_equal]

/-- Any two endomorphisms of the unit object commute under composition (Eckmann–Hilton).

See more: Carqueville–Runkel, Introductory lectures on topological quantum field theory, §3.2,
unnumbered (p. 24).
Catalogue: qt-def-free-symmetric-monoidal-category-on-a-graph-objects-and-morp. -/
lemma endUnit_comp_comm (f g : 𝟙_ C ⟶ 𝟙_ C) : f ≫ g = g ≫ f := by
  rw [← cancel_epi (λ_ (𝟙_ C)).hom]
  calc (λ_ (𝟙_ C)).hom ≫ f ≫ g = (f ▷ 𝟙_ C ≫ (λ_ (𝟙_ C)).hom) ≫ g := by
        rw [unitors_equal, rightUnitor_naturality, Category.assoc]
    _ = f ▷ 𝟙_ C ≫ 𝟙_ C ◁ g ≫ (λ_ (𝟙_ C)).hom := by
        rw [Category.assoc, leftUnitor_naturality]
    _ = 𝟙_ C ◁ g ≫ f ▷ 𝟙_ C ≫ (λ_ (𝟙_ C)).hom := by
        rw [← whisker_exchange_assoc]
    _ = (λ_ (𝟙_ C)).hom ≫ g ≫ f := by
        rw [unitors_equal, rightUnitor_naturality, ← Category.assoc, ← unitors_equal,
          leftUnitor_naturality, Category.assoc]

/-- The monoid `End (𝟙_ C)` is commutative.

See more: Carqueville–Runkel, Introductory lectures on topological quantum field theory, §3.2,
unnumbered (p. 24).
Catalogue: qt-def-free-symmetric-monoidal-category-on-a-graph-objects-and-morp. -/
lemma endUnit_commute (f g : End (𝟙_ C)) : Commute f g :=
  endUnit_comp_comm g f

/-- The monoid map `(ℕ × ℕ, +) → End (𝟙_ C)`, `(m, n) ↦ g₁ ^ m * g₂ ^ n`.

See more: Carqueville–Runkel, Introductory lectures on topological quantum field theory, §3.2,
unnumbered (p. 24).
Catalogue: qt-def-free-symmetric-monoidal-category-on-a-graph-objects-and-morp. -/
def pairHom (g₁ g₂ : End (𝟙_ C)) : Multiplicative (ℕ × ℕ) →* End (𝟙_ C) where
  toFun z := g₁ ^ (Multiplicative.toAdd z).1 * g₂ ^ (Multiplicative.toAdd z).2
  map_one' := by
    simp only [toAdd_one, Prod.fst_zero, pow_zero, End.one_def, Prod.snd_zero, End.mul_def,
      Category.comp_id]
  map_mul' x y := by
    simp only [toAdd_mul, Prod.fst_add, Prod.snd_add, pow_add]
    rw [mul_assoc, mul_assoc, ← mul_assoc (g₂ ^ _) (g₁ ^ _),
      ((endUnit_commute g₁ g₂).pow_pow _ _).symm.eq, mul_assoc]

end Unit

section FromEnd

universe v' u'

variable {M : Type} [CommMonoid M] {C : Type u'} [Category.{v'} C] [MonoidalCategory C]

/-- The functor `B M ⥤ C` at the unit object of `C`, given by a monoid map `M → End (𝟙_ C)`.

See more: Carqueville–Runkel, Introductory lectures on topological quantum field theory, §3.2,
unnumbered (p. 24).
Catalogue: qt-def-free-symmetric-monoidal-category-on-a-graph-objects-and-morp. -/
abbrev unitFunctor (φ : M →* End (𝟙_ C)) : BM M ⥤ C :=
  { obj := fun _ => 𝟙_ C
    map := fun f => φ (BM.elt f)
    map_id := fun _ => map_one φ
    map_comp := fun f g => by rw [BM.elt_comp, map_mul, End.mul_def] }

/-- `unitFunctor φ` sends a morphism to the image of its element under `φ`.

See more: Carqueville–Runkel, Introductory lectures on topological quantum field theory, §3.2,
unnumbered (p. 24).
Catalogue: qt-def-free-symmetric-monoidal-category-on-a-graph-objects-and-morp. -/
lemma unitFunctor_map (φ : M →* End (𝟙_ C)) {X Y : BM M} (f : X ⟶ Y) :
    (unitFunctor φ).map f = φ (BM.elt f) := rfl

/-- `unitFunctor φ` sends a morphism whose element is `1` to the identity.

See more: Carqueville–Runkel, Introductory lectures on topological quantum field theory, §3.2,
unnumbered (p. 24).
Catalogue: qt-def-free-symmetric-monoidal-category-on-a-graph-objects-and-morp. -/
lemma unitFunctor_map_eq_id (φ : M →* End (𝟙_ C)) {X Y : BM M} (f : X ⟶ Y)
    (hf : BM.elt f = 1) : (unitFunctor φ).map f = 𝟙 (𝟙_ C) := by
  rw [unitFunctor_map, hf, map_one, End.one_def]

variable [SymmetricCategory C]

/-- `unitFunctor φ` is lax braided monoidal, with `ε = 𝟙` and `μ = λ_ (𝟙_ C)`.

See more: Carqueville–Runkel, Introductory lectures on topological quantum field theory, §3.2,
unnumbered (p. 24).
Catalogue: qt-def-free-symmetric-monoidal-category-on-a-graph-objects-and-morp. -/
instance unitFunctor_laxBraided (φ : M →* End (𝟙_ C)) : (unitFunctor φ).LaxBraided where
  ε := 𝟙 _
  μ _ _ := (λ_ (𝟙_ C)).hom
  μ_natural_left f _ := by
    rw [unitFunctor_map, unitFunctor_map, BM.elt_whiskerRight]
    exact whiskerRight_leftUnitor _
  μ_natural_right _ f := by
    rw [unitFunctor_map, unitFunctor_map, BM.elt_whiskerLeft]
    exact leftUnitor_naturality _
  associativity _ _ _ := by
    rw [unitFunctor_map, BM.elt_associator_hom, map_one, End.one_def]
    exact leftUnitor_unit_assoc
  left_unitality _ := by
    rw [unitFunctor_map, BM.elt_leftUnitor_hom, map_one, End.one_def]
    exact leftUnitor_unit_left
  right_unitality _ := by
    rw [unitFunctor_map, BM.elt_rightUnitor_hom, map_one, End.one_def]
    exact leftUnitor_unit_right
  braided _ _ := by
    rw [unitFunctor_map, BM.elt_braiding_hom, map_one, End.one_def]
    exact leftUnitor_unit_braiding

/-- `unitFunctor φ` as an object of `Fun^{⊗,sym}(B M, C)`.

See more: Carqueville–Runkel, Introductory lectures on topological quantum field theory, §3.2,
unnumbered (p. 24).
Catalogue: qt-def-free-symmetric-monoidal-category-on-a-graph-objects-and-morp. -/
def unitSBF (φ : M →* End (𝟙_ C)) : StrongBraidedFunctor (BM M) C :=
  ⟨LaxBraidedFunctor.of (unitFunctor φ), show IsIso (𝟙 _) from inferInstance,
    fun _ _ => show IsIso (λ_ (𝟙_ C)).hom from inferInstance⟩

end FromEnd

section Helpers

universe v' u'

variable {C : Type u'} [Category.{v'} C] [MonoidalCategory C]

/-- The unit map of a lax monoidal functor intertwines `λ_ (𝟙_ C)` with its `μ` at the unit.

See more: Carqueville–Runkel, Introductory lectures on topological quantum field theory, §3.2,
unnumbered (p. 24).
Catalogue: qt-def-free-symmetric-monoidal-category-on-a-graph-objects-and-morp. -/
lemma leftUnitor_ε {F : Type*} [Category F] [MonoidalCategory F] (Θ : F ⥤ C) [Θ.LaxMonoidal] :
    (λ_ (𝟙_ C)).hom ≫ ε Θ = (ε Θ ⊗ₘ ε Θ) ≫ μ Θ (𝟙_ F) (𝟙_ F) ≫ Θ.map (λ_ (𝟙_ F)).hom := by
  rw [tensorHom_def', Category.assoc, ← left_unitality, leftUnitor_naturality]

variable [BraidedCategory C]

/-- An isomorphism of `F^{G₀,G₁}(C)` from an isomorphism of symmetric monoidal functors that
commutes with the generators.

See more: Carqueville–Runkel, Introductory lectures on topological quantum field theory, §3.2,
unnumbered (p. 24).
Catalogue: qt-def-free-symmetric-monoidal-category-on-a-graph-objects-and-morp. -/
def graphModelIsoMk {F₀ : Type*} [Category F₀] [MonoidalCategory F₀] [BraidedCategory F₀]
    {G₁ : Type*} {s t : G₁ → F₀} {P Q : GraphModel s t C} (i : P.fn ≅ Q.fn)
    (h : ∀ f, P.gen f ≫ (StrongBraidedFunctor.toNatTrans i.hom).app (t f) =
      (StrongBraidedFunctor.toNatTrans i.hom).app (s f) ≫ Q.gen f) : P ≅ Q where
  hom := ⟨i.hom, h⟩
  inv := ⟨i.inv, fun f => by
    have e₁ (X : F₀) : (StrongBraidedFunctor.toNatTrans i.hom).app X ≫
        (StrongBraidedFunctor.toNatTrans i.inv).app X = 𝟙 _ := by
      rw [← NatTrans.comp_app, ← StrongBraidedFunctor.toNatTrans_comp, i.hom_inv_id]; rfl
    have e₂ (X : F₀) : (StrongBraidedFunctor.toNatTrans i.inv).app X ≫
        (StrongBraidedFunctor.toNatTrans i.hom).app X = 𝟙 _ := by
      rw [← NatTrans.comp_app, ← StrongBraidedFunctor.toNatTrans_comp, i.inv_hom_id]; rfl
    calc Q.gen f ≫ (StrongBraidedFunctor.toNatTrans i.inv).app (t f)
        = ((StrongBraidedFunctor.toNatTrans i.inv).app (s f) ≫
            (StrongBraidedFunctor.toNatTrans i.hom).app (s f)) ≫ Q.gen f ≫
            (StrongBraidedFunctor.toNatTrans i.inv).app (t f) := by
          rw [e₂, Category.id_comp]
      _ = (StrongBraidedFunctor.toNatTrans i.inv).app (s f) ≫
            (P.gen f ≫ (StrongBraidedFunctor.toNatTrans i.hom).app (t f)) ≫
            (StrongBraidedFunctor.toNatTrans i.inv).app (t f) := by
          rw [h f]; simp only [Category.assoc]
      _ = (StrongBraidedFunctor.toNatTrans i.inv).app (s f) ≫ P.gen f := by
          rw [Category.assoc, e₁, Category.comp_id]⟩
  hom_inv_id := GraphModel.Hom.ext i.hom_inv_id
  inv_hom_id := GraphModel.Hom.ext i.inv_hom_id

end Helpers

section GraphBN

universe v' u'

/-- `B(ℕ, +)`: one object, the morphisms the natural numbers, composition and tensor product
both addition.

See more: Carqueville–Runkel, Introductory lectures on topological quantum field theory, §3.2,
unnumbered (p. 24).
Catalogue: qt-def-free-symmetric-monoidal-category-on-a-graph-objects-and-morp. -/
abbrev BN : Type := BM (Multiplicative ℕ)

/-- The number `n` as an endomorphism of the object of `B(ℕ, +)`.

See more: Carqueville–Runkel, Introductory lectures on topological quantum field theory, §3.2,
unnumbered (p. 24).
Catalogue: qt-def-free-symmetric-monoidal-category-on-a-graph-objects-and-morp. -/
abbrev homBN (n : ℕ) : (BM.pt : BN) ⟶ BM.pt := BM.hom (Multiplicative.ofAdd n)

/-- Non-degeneracy of the base `B(ℕ, +)`: the morphism `1` is not the identity.
See more: Carqueville–Runkel, Introductory lectures on topological quantum field theory, §3.2,
unnumbered (p. 24).
Catalogue: qt-def-free-symmetric-monoidal-category-on-a-graph-objects-and-morp. -/
theorem homBN_one_ne_id : homBN 1 ≠ 𝟙 _ := fun h =>
  absurd (congrArg BM.elt h) (by decide)

/-- There is no monoidal transformation from the identity of `B(ℕ, +)` to the trivial functor:
naturality at `1` would force `1 = 0`.
See more: Carqueville–Runkel, Introductory lectures on topological quantum field theory, §3.2,
unnumbered (p. 24). -/
theorem isEmpty_hom_idSBF_trivSBF_bN :
    IsEmpty (idSBF BN ⟶ trivSBF (Multiplicative ℕ) (Multiplicative ℕ)) := by
  refine ⟨fun θ => ?_⟩
  have h := congrArg BM.elt ((StrongBraidedFunctor.toNatTrans θ).naturality (homBN 1))
  change BM.elt ((StrongBraidedFunctor.toNatTrans θ).app BM.pt) * Multiplicative.ofAdd 1 =
    1 * BM.elt ((StrongBraidedFunctor.toNatTrans θ).app BM.pt) at h
  rw [one_mul, mul_eq_left] at h
  exact absurd h (by decide)

/-- The source's assumption fails at `F₀ = B(ℕ, +)`: for no set `G₀` and no `ι` is `B(ℕ, +)`
free symmetric monoidal on `G₀` (tested against targets in the universes `(0, 0)`): the identity
and the trivial functor restrict along `ι` to isomorphic functors, but admit no transformation.
See more: Carqueville–Runkel, Introductory lectures on topological quantum field theory, §3.2,
unnumbered (p. 22); this concerns the source's definition of a free symmetric monoidal
category on a set of generators. -/
theorem not_isFreeSymmetricMonoidal_bN {G₀ : Type*} (ι : Discrete G₀ ⥤ BN) :
    ¬ IsFreeSymmetricMonoidal.{_, 0, 0, 0, 0} G₀ BN ι := fun h => by
  have := h.universal BN
  let R := StrongBraidedFunctor.restrict (C := BN) ι
  let α : R.obj (idSBF BN) ⟶ R.obj (trivSBF (Multiplicative ℕ) (Multiplicative ℕ)) :=
    Discrete.natTrans fun _ => BM.hom 1
  exact (isEmpty_hom_idSBF_trivSBF_bN).false (R.preimage α)

variable {C : Type u'} [Category.{v'} C] [MonoidalCategory C] [SymmetricCategory C]

omit [MonoidalCategory C] [SymmetricCategory C] in
/-- A functor out of `B(ℕ, +)` sends `n + 1` to the composite of its values at `1` and `n`.

See more: Carqueville–Runkel, Introductory lectures on topological quantum field theory, §3.2,
unnumbered (p. 24). -/
lemma map_homBN_succ (Φ : BN ⥤ C) (n : ℕ) :
    Φ.map (homBN (n + 1)) = Φ.map (homBN 1) ≫ Φ.map (homBN n) := by
  rw [← Φ.map_comp]
  rfl

/-- The generator of a symmetric monoidal functor out of `B(ℕ, +)`, carried to `𝟙_ C`.

See more: Carqueville–Runkel, Introductory lectures on topological quantum field theory, §3.2,
unnumbered (p. 24). -/
noncomputable def genEndN (Φ : StrongBraidedFunctor BN C) : End (𝟙_ C) :=
  haveI := Φ.property.1
  ε Φ.obj.toFunctor ≫ Φ.obj.map (homBN 1) ≫ inv (ε Φ.obj.toFunctor)

/-- `genEndN Φ ^ n` is the value of `Φ` at `n`, carried to `𝟙_ C`.

See more: Carqueville–Runkel, Introductory lectures on topological quantum field theory, §3.2,
unnumbered (p. 24). -/
lemma genEndN_pow (Φ : StrongBraidedFunctor BN C) (n : ℕ) :
    (genEndN Φ ^ n : End (𝟙_ C)) ≫ ε Φ.obj.toFunctor =
      ε Φ.obj.toFunctor ≫ Φ.obj.map (homBN n) := by
  have := Φ.property.1
  induction n with
  | zero =>
    have h₀ : Φ.obj.map (homBN 0) = 𝟙 _ := Φ.obj.toFunctor.map_id _
    rw [h₀, pow_zero, End.one_def, Category.id_comp]
    exact (Category.comp_id _).symm
  | succ n ih =>
    rw [pow_succ, End.mul_def, Category.assoc, ih, map_homBN_succ Φ.obj.toFunctor, genEndN]
    simp

/-- `B(ℕ × ℕ, +)`: one object, the morphisms the pairs of natural numbers, composition and
tensor product both addition.

See more: Carqueville–Runkel, Introductory lectures on topological quantum field theory, §3.2,
unnumbered (p. 24). -/
abbrev BN2 : Type := BM (Multiplicative (ℕ × ℕ))

/-- The inclusion of the first factor, `n ↦ (n, 0)`, as a monoid map.

See more: Carqueville–Runkel, Introductory lectures on topological quantum field theory, §3.2,
unnumbered (p. 24). -/
def inl : Multiplicative ℕ →* Multiplicative (ℕ × ℕ) :=
  AddMonoidHom.toMultiplicative (AddMonoidHom.inl ℕ ℕ)

/-- The inclusion `J : B(ℕ, +) ⥤ B(ℕ × ℕ, +)`, `n ↦ (n, 0)`.

See more: Carqueville–Runkel, Introductory lectures on topological quantum field theory, §3.2,
unnumbered (p. 24). -/
abbrev incl : BN ⥤ BN2 :=
  { obj := fun _ => BM.pt
    map := fun f => BM.hom (inl (BM.elt f))
    map_id := fun _ => map_one inl
    map_comp := fun f g => map_mul inl (BM.elt g) (BM.elt f) }

/-- `J` is monoidal, with identity structure maps.

See more: Carqueville–Runkel, Introductory lectures on topological quantum field theory, §3.2,
unnumbered (p. 24).
Catalogue: qt-def-free-symmetric-monoidal-category-on-a-graph-objects-and-morp. -/
def inclCoreMonoidal : incl.CoreMonoidal where
  εIso := BM.oneIso _ _
  μIso _ _ := BM.oneIso _ _
  μIso_hom_natural_left _ _ := BM.hom_ext (by
    simp only [BM.elt_comp, BM.elt_oneIso_hom, BM.elt_whiskerRight, BM.elt_hom, one_mul, mul_one])
  μIso_hom_natural_right _ _ := BM.hom_ext (by
    simp only [BM.elt_comp, BM.elt_oneIso_hom, BM.elt_whiskerLeft, BM.elt_hom, one_mul, mul_one])
  associativity _ _ _ := BM.hom_ext (by
    simp only [BM.elt_associator_hom, map_one, BM.elt_comp, BM.elt_hom, BM.elt_oneIso_hom,
      mul_one, BM.elt_whiskerRight, BM.elt_whiskerLeft])
  left_unitality _ := BM.hom_ext (by
    simp only [BM.elt_leftUnitor_hom, map_one, BM.elt_comp, BM.elt_hom, BM.elt_oneIso_hom,
      mul_one, BM.elt_whiskerRight])
  right_unitality _ := BM.hom_ext (by
    simp only [BM.elt_rightUnitor_hom, map_one, BM.elt_comp, BM.elt_hom, BM.elt_oneIso_hom,
      mul_one, BM.elt_whiskerLeft])

/-- `J` is braided (symmetric) monoidal.

See more: Carqueville–Runkel, Introductory lectures on topological quantum field theory, §3.2,
unnumbered (p. 24).
Catalogue: qt-def-free-symmetric-monoidal-category-on-a-graph-objects-and-morp. -/
instance : incl.Braided :=
  { inclCoreMonoidal.toMonoidal with braided := fun _ _ => BM.hom_ext (by
    simp only [BM.elt_braiding_hom, map_one, BM.elt_comp, BM.elt_hom, one_mul, mul_one]; rfl) }

/-- Source and target of the new generating morphism: the unit object of `B(ℕ, +)`.

See more: Carqueville–Runkel, Introductory lectures on topological quantum field theory, §3.2,
unnumbered (p. 24).
Catalogue: qt-def-free-symmetric-monoidal-category-on-a-graph-objects-and-morp. -/
abbrev sU : Unit → BN := fun _ => 𝟙_ BN

/-- The pair `(m, n)` as an endomorphism of the object of `B(ℕ × ℕ, +)`.

See more: Carqueville–Runkel, Introductory lectures on topological quantum field theory, §3.2,
unnumbered (p. 24).
Catalogue: qt-def-free-symmetric-monoidal-category-on-a-graph-objects-and-morp. -/
abbrev homP (m n : ℕ) : (BM.pt : BN2) ⟶ BM.pt := BM.hom (Multiplicative.ofAdd (m, n))

/-- The new generating morphism `g : 𝟙 → 𝟙`, sent to `(0, 1)`.

See more: Carqueville–Runkel, Introductory lectures on topological quantum field theory, §3.2,
unnumbered (p. 24).
Catalogue: qt-def-free-symmetric-monoidal-category-on-a-graph-objects-and-morp. -/
def jgen : ∀ f : Unit, incl.obj (sU f) ⟶ incl.obj (sU f) := fun _ => homP 0 1

/-- Non-degeneracy of the generator: it is not in the image of `J` (its second coordinate is
`1`, that of every `J f` is `0`).

See more: Carqueville–Runkel, Introductory lectures on topological quantum field theory, §3.2,
unnumbered (p. 24).
Catalogue: qt-def-free-symmetric-monoidal-category-on-a-graph-objects-and-morp. -/
theorem incl_map_ne_jgen {X Y : BN} (f : X ⟶ Y) : incl.map f ≠ jgen () := fun h =>
  Nat.zero_ne_one (congrArg (fun z => (Multiplicative.toAdd (BM.elt z)).2) h)

omit [MonoidalCategory C] [SymmetricCategory C] in
/-- A functor out of `B(ℕ × ℕ, +)` sends `(m, n + 1)` to the composite of its values at
`(0, 1)` and `(m, n)`.

See more: Carqueville–Runkel, Introductory lectures on topological quantum field theory, §3.2,
unnumbered (p. 24).
Catalogue: qt-def-free-symmetric-monoidal-category-on-a-graph-objects-and-morp. -/
lemma map_homP_succ (Φ : BN2 ⥤ C) (m n : ℕ) :
    Φ.map (homP m (n + 1)) = Φ.map (homP 0 1) ≫ Φ.map (homP m n) := by
  rw [← Φ.map_comp]
  rfl

omit [MonoidalCategory C] [SymmetricCategory C] in
/-- A morphism at the object of `B(ℕ × ℕ, +)` commuting with the values at every `(m, 0)` and at
`(0, 1)` commutes with all.

See more: Carqueville–Runkel, Introductory lectures on topological quantum field theory, §3.2,
unnumbered (p. 24).
Catalogue: qt-def-free-symmetric-monoidal-category-on-a-graph-objects-and-morp. -/
lemma comm_of_gens {Φ Ψ : BN2 ⥤ C} (a : Φ.obj BM.pt ⟶ Ψ.obj BM.pt)
    (h₀ : ∀ m : ℕ, Φ.map (homP m 0) ≫ a = a ≫ Ψ.map (homP m 0))
    (h₁ : Φ.map (homP 0 1) ≫ a = a ≫ Ψ.map (homP 0 1)) (m n : ℕ) :
    Φ.map (homP m n) ≫ a = a ≫ Ψ.map (homP m n) := by
  induction n with
  | zero => exact h₀ m
  | succ n ih =>
    rw [map_homP_succ Φ, map_homP_succ Ψ, Category.assoc, ih, reassoc_of% h₁]

/-- The comparison functor `Fun^{⊗,sym}(B(ℕ × ℕ, +), C) ⥤ F^{G₀,G₁}(C)` of the instance.

See more: Carqueville–Runkel, Introductory lectures on topological quantum field theory, §3.2,
unnumbered (p. 24).
Catalogue: qt-def-free-symmetric-monoidal-category-on-a-graph-objects-and-morp. -/
abbrev restrictBN2 (C : Type u') [Category.{v'} C] [MonoidalCategory C] [SymmetricCategory C] :=
  StrongBraidedFunctor.graphRestrict (C := C) (s := sU) (t := sU) incl jgen

/-- Fullness: a morphism of `F^{G₀,G₁}(C)` between restrictions lifts.

See more: Carqueville–Runkel, Introductory lectures on topological quantum field theory, §3.2,
unnumbered (p. 24).
Catalogue: qt-def-free-symmetric-monoidal-category-on-a-graph-objects-and-morp. -/
def restrictBN2Preimage {Φ Ψ : StrongBraidedFunctor BN2 C}
    (θ : (restrictBN2 C).obj Φ ⟶ (restrictBN2 C).obj Ψ) : Φ ⟶ Ψ := by
  let a : Φ.obj.obj BM.pt ⟶ Ψ.obj.obj BM.pt := (StrongBraidedFunctor.toNatTrans θ.nat).app (𝟙_ BN)
  have hnat := comm_of_gens (Φ := Φ.obj.toFunctor) (Ψ := Ψ.obj.toFunctor) a
    (fun m => (StrongBraidedFunctor.toNatTrans θ.nat).naturality (homBN m)) (θ.comm ())
  let η : Φ.obj.toFunctor ⟶ Ψ.obj.toFunctor :=
    { app := fun _ => a
      naturality := fun _ _ f =>
        hnat (Multiplicative.toAdd (BM.elt f)).1 (Multiplicative.toAdd (BM.elt f)).2 }
  have hm := θ.nat.hom.hom.isMonoidal
  have hΦ : Φ.obj.map (ε incl) = 𝟙 (Φ.obj.obj (incl.obj (𝟙_ BN))) := Φ.obj.toFunctor.map_id _
  have hΨ : Ψ.obj.map (ε incl) = 𝟙 (Ψ.obj.obj (incl.obj (𝟙_ BN))) := Ψ.obj.toFunctor.map_id _
  have hΦ' : Φ.obj.map (μ incl (𝟙_ BN) (𝟙_ BN)) =
      𝟙 (Φ.obj.obj (incl.obj (𝟙_ BN ⊗ 𝟙_ BN))) := Φ.obj.toFunctor.map_id _
  have hΨ' : Ψ.obj.map (μ incl (𝟙_ BN) (𝟙_ BN)) =
      𝟙 (Ψ.obj.obj (incl.obj (𝟙_ BN ⊗ 𝟙_ BN))) := Ψ.obj.toFunctor.map_id _
  have e₁ : ε Φ.obj.toFunctor ≫ Φ.obj.map (ε incl) = ε Φ.obj.toFunctor := by
    rw [hΦ]; exact Category.comp_id _
  have e₂ : ε Ψ.obj.toFunctor ≫ Ψ.obj.map (ε incl) = ε Ψ.obj.toFunctor := by
    rw [hΨ]; exact Category.comp_id _
  have e₃ : μ Φ.obj.toFunctor BM.pt BM.pt ≫ Φ.obj.map (μ incl (𝟙_ BN) (𝟙_ BN)) =
      μ Φ.obj.toFunctor BM.pt BM.pt := by
    rw [hΦ']; exact Category.comp_id _
  have e₄ : μ Ψ.obj.toFunctor BM.pt BM.pt ≫ Ψ.obj.map (μ incl (𝟙_ BN) (𝟙_ BN)) =
      μ Ψ.obj.toFunctor BM.pt BM.pt := by
    rw [hΨ']; exact Category.comp_id _
  have : NatTrans.IsMonoidal η := by
    constructor
    · have h : (ε Φ.obj.toFunctor ≫ Φ.obj.map (ε incl)) ≫ a =
          ε Ψ.obj.toFunctor ≫ Ψ.obj.map (ε incl) := hm.unit
      rw [e₁, e₂] at h
      exact h
    · intro X Y
      have h : (μ Φ.obj.toFunctor BM.pt BM.pt ≫ Φ.obj.map (μ incl (𝟙_ BN) (𝟙_ BN))) ≫ a =
          (a ⊗ₘ a) ≫ μ Ψ.obj.toFunctor BM.pt BM.pt ≫ Ψ.obj.map (μ incl (𝟙_ BN) (𝟙_ BN)) :=
        hm.tensor (𝟙_ BN) (𝟙_ BN)
      rw [e₃, e₄] at h
      exact h
  exact ObjectProperty.homMk (LaxBraidedFunctor.homMk η)

/-- The endomorphism of `𝟙_ C` that an object of `F^{G₀,G₁}(C)` of the instance names: its new
generator, carried to the unit along `ε`.

See more: Carqueville–Runkel, Introductory lectures on topological quantum field theory, §3.2,
unnumbered (p. 24).
Catalogue: qt-def-free-symmetric-monoidal-category-on-a-graph-objects-and-morp. -/
noncomputable def genEndP (P : GraphModel sU sU C) : End (𝟙_ C) :=
  haveI := P.fn.property.1
  ε P.fn.obj.toFunctor ≫ P.gen () ≫ inv (ε P.fn.obj.toFunctor)

/-- Essential surjectivity: the symmetric monoidal functor `B(ℕ × ℕ, +) ⥤ C` at the unit sending
`(m, n)` to `g₁ ^ m * g₂ ^ n`, with `g₁` the value of `P.fn` at `1` and `g₂` the new generator,
both carried to the unit.

See more: Carqueville–Runkel, Introductory lectures on topological quantum field theory, §3.2,
unnumbered (p. 24).
Catalogue: qt-def-free-symmetric-monoidal-category-on-a-graph-objects-and-morp. -/
noncomputable def restrictBN2Obj (P : GraphModel sU sU C) : StrongBraidedFunctor BN2 C :=
  unitSBF (pairHom (genEndN P.fn) (genEndP P))

/-- The restriction of `restrictBN2Obj P` is isomorphic to `P`, by `ε` of `P.fn`.

See more: Carqueville–Runkel, Introductory lectures on topological quantum field theory, §3.2,
unnumbered (p. 24).
Catalogue: qt-def-free-symmetric-monoidal-category-on-a-graph-objects-and-morp. -/
noncomputable def restrictBN2ObjIso (P : GraphModel sU sU C) :
    (restrictBN2 C).obj (restrictBN2Obj P) ≅ P := by
  let φ := pairHom (genEndN P.fn) (genEndP P)
  let e : ∀ X : BN, (incl ⋙ unitFunctor φ).obj X ≅ P.fn.obj.obj X := fun _ =>
    @asIso _ _ _ _ (ε P.fn.obj.toFunctor) P.fn.property.1
  refine graphModelIsoMk (ObjectProperty.isoMk _ (LaxBraidedFunctor.isoOfComponents e
    (fun {X Y} f => ?_) ?_ fun X Y => ?_)) fun _ => ?_
  · have h := genEndN_pow P.fn (Multiplicative.toAdd (BM.elt f))
    change (genEndN P.fn ^ Multiplicative.toAdd (BM.elt f) * genEndP P ^ 0) ≫
      ε P.fn.obj.toFunctor = _
    rw [pow_zero, mul_one]
    exact h
  · change (𝟙 _ ≫ (unitFunctor φ).map (ε incl)) ≫ ε P.fn.obj.toFunctor = ε P.fn.obj.toFunctor
    rw [unitFunctor_map_eq_id φ (ε incl) rfl]
    simp only [Category.comp_id, Category.id_comp]
  · change ((λ_ (𝟙_ C)).hom ≫ (unitFunctor φ).map (μ incl (𝟙_ BN) (𝟙_ BN))) ≫
      ε P.fn.obj.toFunctor = (ε P.fn.obj.toFunctor ⊗ₘ ε P.fn.obj.toFunctor) ≫
        μ P.fn.obj.toFunctor (𝟙_ BN) (𝟙_ BN)
    rw [unitFunctor_map_eq_id φ (μ incl (𝟙_ BN) (𝟙_ BN)) rfl, Category.comp_id]
    have hlu : P.fn.obj.map (λ_ (𝟙_ BN)).hom = 𝟙 (P.fn.obj.obj (𝟙_ BN)) :=
      P.fn.obj.toFunctor.map_id _
    have hlu' : μ P.fn.obj.toFunctor (𝟙_ BN) (𝟙_ BN) ≫ P.fn.obj.map (λ_ (𝟙_ BN)).hom =
        μ P.fn.obj.toFunctor (𝟙_ BN) (𝟙_ BN) := by
      rw [hlu]; exact Category.comp_id _
    have h := leftUnitor_ε P.fn.obj.toFunctor
    rw [hlu'] at h
    exact h
  · change (genEndN P.fn ^ 0 * genEndP P ^ 1) ≫ ε P.fn.obj.toFunctor =
      ε P.fn.obj.toFunctor ≫ P.gen ()
    rw [pow_zero, one_mul, pow_one]
    simp only [genEndP, Category.assoc, IsIso.inv_hom_id, Category.comp_id]

/-- The declaration holds, non-degenerately, at the base `F₀ = B(ℕ, +)`, which is free on no set:
`B(ℕ × ℕ, +)` is free symmetric monoidal on the graph over `F₀ = B(ℕ, +)` with one further
generating morphism `g : 𝟙 → 𝟙`, via the inclusion `J : n ↦ (n, 0)` and `j g = (0, 1)`:
for every symmetric monoidal `C`, restriction is an equivalence
`Fun^{⊗,sym}(B(ℕ × ℕ, +), C) ≌ F^{G₀,G₁}(C)`.
See more: Carqueville–Runkel, Introductory lectures on topological quantum field theory, §3.2,
unnumbered (p. 24).
Catalogue: qt-def-free-symmetric-monoidal-category-on-a-graph-objects-and-morp. -/
theorem isFreeSymmetricMonoidalOnGraph_bN2 :
    IsFreeSymmetricMonoidalOnGraph.{0, 0, 0, 0, 0, v', u'} (s := sU) (t := sU) incl jgen where
  universal C _ _ _ := by
    let R := restrictBN2 C
    have : R.Faithful := ⟨fun {Φ Ψ θ θ'} h => by
      ext X
      exact congrArg (fun φ : R.obj Φ ⟶ R.obj Ψ =>
        (StrongBraidedFunctor.toNatTrans φ.nat).app (𝟙_ BN)) h⟩
    have : R.Full := ⟨fun θ => ⟨restrictBN2Preimage θ, by
      apply GraphModel.Hom.ext
      ext X
      rfl⟩⟩
    have : R.EssSurj := ⟨fun P => ⟨restrictBN2Obj P, ⟨restrictBN2ObjIso P⟩⟩⟩
    exact { }

end GraphBN

/-- The one-object discrete symmetric monoidal category `D1`, free on the empty set.

See more: Carqueville–Runkel, Introductory lectures on topological quantum field theory, §3.2,
unnumbered (p. 24).
Catalogue: qt-def-free-symmetric-monoidal-category-on-a-graph-objects-and-morp. -/
abbrev D1 : Type := Discrete PUnit.{1}

/-- `D1` is symmetric monoidal (all its morphisms are identities).

See more: Carqueville–Runkel, Introductory lectures on topological quantum field theory, §3.2,
unnumbered (p. 24).
Catalogue: qt-def-free-symmetric-monoidal-category-on-a-graph-objects-and-morp. -/
instance : SymmetricCategory D1 :=
  { (inferInstance : BraidedCategory D1) with symmetry := fun _ _ => Subsingleton.elim _ _ }

section D1Unit

variable (C : Type*) [Category C] [MonoidalCategory C] [SymmetricCategory C]

/-- The constant symmetric monoidal functor `D1 ⥤ C` at the unit object.

See more: Carqueville–Runkel, Introductory lectures on topological quantum field theory, §3.2,
unnumbered (p. 24).
Catalogue: qt-def-free-symmetric-monoidal-category-on-a-graph-objects-and-morp. -/
def unitSBFD1 : StrongBraidedFunctor D1 C :=
  ⟨(CommMon.equivLaxBraidedFunctorPUnit (C := C)).inverse.obj (CommMon.trivial C),
    show IsIso (𝟙 _) from inferInstance, fun _ _ => show IsIso (λ_ _).hom from inferInstance⟩

variable {C}

/-- The structure map `μ` of a symmetric monoidal functor out of `D1` is forced by `ε`.

See more: Carqueville–Runkel, Introductory lectures on topological quantum field theory, §3.2,
unnumbered (p. 24).
Catalogue: qt-def-free-symmetric-monoidal-category-on-a-graph-objects-and-morp. -/
lemma whiskerRight_ε_μ (Θ : StrongBraidedFunctor D1 C) :
    ε Θ.obj.toFunctor ▷ Θ.obj.obj (𝟙_ D1) ≫ μ Θ.obj.toFunctor (𝟙_ D1) (𝟙_ D1) =
      (λ_ _).hom := by
  have h : (λ_ (𝟙_ D1)).hom = 𝟙 _ := Subsingleton.elim _ _
  rw [left_unitality Θ.obj.toFunctor (𝟙_ D1), h, Θ.obj.toFunctor.map_id, Category.comp_id]

/-- Monoidal transformations out of `D1` are determined by the unit law.

See more: Carqueville–Runkel, Introductory lectures on topological quantum field theory, §3.2,
unnumbered (p. 24).
Catalogue: qt-def-free-symmetric-monoidal-category-on-a-graph-objects-and-morp. -/
lemma natTrans_app_eq_of_D1 {Φ Ψ : StrongBraidedFunctor D1 C} (θ θ' : Φ ⟶ Ψ) (X : D1) :
    (StrongBraidedFunctor.toNatTrans θ).app X = (StrongBraidedFunctor.toNatTrans θ').app X := by
  have := Φ.property.1
  exact (cancel_epi (ε Φ.obj.toFunctor)).1
    (θ.hom.hom.isMonoidal.unit.trans θ'.hom.hom.isMonoidal.unit.symm)

end D1Unit

/-- The source's assumption holds at `F₀ = D1`: `D1` is free symmetric monoidal on the empty set
(for targets in the universes `(0, 0)`).
See more: Carqueville–Runkel, Introductory lectures on topological quantum field theory, §3.2,
unnumbered (p. 22).
Catalogue: qt-def-free-symmetric-monoidal-category-on-a-graph-objects-and-morp. -/
theorem isFreeSymmetricMonoidal_pEmpty :
    IsFreeSymmetricMonoidal.{0, 0, 0, 0, 0} PEmpty D1 (Discrete.functor PEmpty.elim) where
  universal C _ _ _ := by
    let R := StrongBraidedFunctor.restrict (C := C) (Discrete.functor (PEmpty.elim : _ → D1))
    have : R.Faithful := ⟨fun {Φ Ψ θ θ'} _ => by
      ext X
      exact natTrans_app_eq_of_D1 θ θ' X⟩
    have : R.Full := ⟨fun {Φ Ψ} α => by
      have := Φ.property.1
      have := Ψ.property.1
      let a := inv (ε Φ.obj.toFunctor) ≫ ε Ψ.obj.toFunctor
      let η : Φ.obj.toFunctor ⟶ Ψ.obj.toFunctor := Discrete.natTrans fun _ => a
      have : NatTrans.IsMonoidal η := by
        constructor
        · exact IsIso.hom_inv_id_assoc _ _
        · intro X Y
          obtain ⟨⟨⟩⟩ := X
          obtain ⟨⟨⟩⟩ := Y
          change μ Φ.obj.toFunctor (𝟙_ D1) (𝟙_ D1) ≫ a = (a ⊗ₘ a) ≫ μ Ψ.obj.toFunctor _ _
          rw [← cancel_epi (ε Φ.obj.toFunctor ▷ Φ.obj.obj (𝟙_ D1)), reassoc_of% whiskerRight_ε_μ,
            tensorHom_def, Category.assoc, ← comp_whiskerRight_assoc, IsIso.hom_inv_id_assoc,
            ← whisker_exchange_assoc, whiskerRight_ε_μ, leftUnitor_naturality]
      exact ⟨ObjectProperty.homMk (LaxBraidedFunctor.homMk η), by ext ⟨x⟩; exact x.elim⟩⟩
    have : R.EssSurj := ⟨fun G => ⟨unitSBFD1 C,
      ⟨NatIso.ofComponents (fun X => PEmpty.elim X.as) fun {X} => PEmpty.elim X.as⟩⟩⟩
    exact { }

/-- The degenerate case `G₁ = ∅` of the source's definition: over the base `F₀ = D1 = F(∅)`,
which is free on a set, `D1` is free symmetric monoidal on the graph `(D1, ∅)` via `𝟭` (for
targets in the universes `(0, 0)`).
See more: Carqueville–Runkel, Introductory lectures on topological quantum field theory, §3.2,
unnumbered (p. 24).
Catalogue: qt-def-free-symmetric-monoidal-category-on-a-graph-objects-and-morp. -/
theorem isFreeSymmetricMonoidalOnGraph_D1 :
    IsFreeSymmetricMonoidalOnGraph.{0, 0, 0, 0, 0, 0, 0} (s := Empty.elim) (t := Empty.elim)
      (𝟭 D1) fun f => f.elim where
  universal C _ _ _ := by
    let R := StrongBraidedFunctor.graphRestrict (C := C) (s := Empty.elim) (t := Empty.elim)
      (𝟭 D1) fun f => f.elim
    have : R.Faithful := ⟨fun h => precomp_id_map_injective (congrArg GraphModel.Hom.nat h)⟩
    have : R.Full := ⟨fun θ => ⟨precompIdPreimage θ.nat, by
      apply GraphModel.Hom.ext; exact precomp_id_map_preimage θ.nat⟩⟩
    have : R.EssSurj := ⟨fun P => ⟨P.fn, ⟨
      { hom := ⟨(precompIdIso P.fn).hom, fun f => f.elim⟩
        inv := ⟨(precompIdIso P.fn).inv, fun f => f.elim⟩
        hom_inv_id := GraphModel.Hom.ext (precompIdIso P.fn).hom_inv_id
        inv_hom_id := GraphModel.Hom.ext (precompIdIso P.fn).inv_hom_id }⟩⟩⟩
    exact { }

end GraphOverNonFreeBase
