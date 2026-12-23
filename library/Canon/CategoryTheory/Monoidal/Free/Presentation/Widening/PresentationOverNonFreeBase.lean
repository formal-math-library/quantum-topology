import Canon.CategoryTheory.Monoidal.Free.Presentation
import Mathlib.Algebra.Group.TypeTags.Basic
import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.CategoryTheory.Monoidal.CoherenceLemmas
import Mathlib.CategoryTheory.SingleObj
import Mathlib.Data.ZMod.Basic

open CategoryTheory MonoidalCategory Functor.LaxMonoidal

namespace PresentationOverNonFreeBase

/-- The one-object category `B M` of a commutative monoid `M`.

See more: Carqueville–Runkel, Introductory lectures on topological quantum field theory,
Definition 3.3 (p. 25).
Catalogue: qt-def-free-symmetric-monoidal-category-on-a-presentation-generator. -/
def BM (M : Type) [CommMonoid M] : Type := SingleObj M

namespace BM

variable {M : Type} [CommMonoid M]

/-- `B M` is a category: composition `f ≫ g` is the product `g * f` in `M`.

See more: Carqueville–Runkel, Introductory lectures on topological quantum field theory,
Definition 3.3 (p. 25).
Catalogue: qt-def-free-symmetric-monoidal-category-on-a-presentation-generator. -/
instance : Category (BM M) := inferInstanceAs (Category (SingleObj M))

/-- The object of `B M`.

See more: Carqueville–Runkel, Introductory lectures on topological quantum field theory,
Definition 3.3 (p. 25).
Catalogue: qt-def-free-symmetric-monoidal-category-on-a-presentation-generator. -/
def pt : BM M := SingleObj.star M

/-- The morphism of `B M` named by an element of `M`.

See more: Carqueville–Runkel, Introductory lectures on topological quantum field theory,
Definition 3.3 (p. 25).
Catalogue: qt-def-free-symmetric-monoidal-category-on-a-presentation-generator. -/
def hom {X Y : BM M} (m : M) : X ⟶ Y := m

/-- The element of `M` that a morphism of `B M` is.

See more: Carqueville–Runkel, Introductory lectures on topological quantum field theory,
Definition 3.3 (p. 25).
Catalogue: qt-def-free-symmetric-monoidal-category-on-a-presentation-generator. -/
def elt {X Y : BM M} (f : X ⟶ Y) : M := f

/-- The morphism named by `m` is `m`.

See more: Carqueville–Runkel, Introductory lectures on topological quantum field theory,
Definition 3.3 (p. 25).
Catalogue: qt-def-free-symmetric-monoidal-category-on-a-presentation-generator. -/
@[simp]
lemma elt_hom {X Y : BM M} (m : M) : elt (hom m : X ⟶ Y) = m := rfl

/-- Composition in `B M` is the product in `M`, in the opposite order.

See more: Carqueville–Runkel, Introductory lectures on topological quantum field theory,
Definition 3.3 (p. 25).
Catalogue: qt-def-free-symmetric-monoidal-category-on-a-presentation-generator. -/
@[simp]
lemma elt_comp {X Y Z : BM M} (f : X ⟶ Y) (g : Y ⟶ Z) : elt (f ≫ g) = elt g * elt f := rfl

/-- The identity of `B M` is the unit of `M`.

See more: Carqueville–Runkel, Introductory lectures on topological quantum field theory,
Definition 3.3 (p. 25).
Catalogue: qt-def-free-symmetric-monoidal-category-on-a-presentation-generator. -/
@[simp]
lemma elt_id (X : BM M) : elt (𝟙 X) = 1 := rfl

/-- Two morphisms of `B M` with the same element are equal.

See more: Carqueville–Runkel, Introductory lectures on topological quantum field theory,
Definition 3.3 (p. 25).
Catalogue: qt-def-free-symmetric-monoidal-category-on-a-presentation-generator. -/
lemma hom_ext {X Y : BM M} {f g : X ⟶ Y} (h : elt f = elt g) : f = g := h

/-- The identity isomorphism between any two objects of `B M`.

See more: Carqueville–Runkel, Introductory lectures on topological quantum field theory,
Definition 3.3 (p. 25).
Catalogue: qt-def-free-symmetric-monoidal-category-on-a-presentation-generator. -/
def oneIso (X Y : BM M) : X ≅ Y where
  hom := hom 1
  inv := hom 1
  hom_inv_id := mul_one (1 : M)
  inv_hom_id := mul_one (1 : M)

/-- The forward map of `oneIso` is the unit of `M`.

See more: Carqueville–Runkel, Introductory lectures on topological quantum field theory,
Definition 3.3 (p. 25).
Catalogue: qt-def-free-symmetric-monoidal-category-on-a-presentation-generator. -/
@[simp]
lemma elt_oneIso_hom (X Y : BM M) : elt (oneIso X Y).hom = 1 := rfl

/-- `B M` is monoidal: the tensor product of morphisms is the product in `M`.

See more: Carqueville–Runkel, Introductory lectures on topological quantum field theory,
Definition 3.3 (p. 25).
Catalogue: qt-def-free-symmetric-monoidal-category-on-a-presentation-generator. -/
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

See more: Carqueville–Runkel, Introductory lectures on topological quantum field theory,
Definition 3.3 (p. 25).
Catalogue: qt-def-free-symmetric-monoidal-category-on-a-presentation-generator. -/
@[simp]
lemma elt_whiskerLeft (X : BM M) {Y Z : BM M} (f : Y ⟶ Z) : elt (X ◁ f) = elt f := rfl

/-- Whiskering on the right leaves the element unchanged.

See more: Carqueville–Runkel, Introductory lectures on topological quantum field theory,
Definition 3.3 (p. 25).
Catalogue: qt-def-free-symmetric-monoidal-category-on-a-presentation-generator. -/
@[simp]
lemma elt_whiskerRight {X Y : BM M} (f : X ⟶ Y) (Z : BM M) : elt (f ▷ Z) = elt f := rfl

/-- The associator is the unit of `M`.

See more: Carqueville–Runkel, Introductory lectures on topological quantum field theory,
Definition 3.3 (p. 25).
Catalogue: qt-def-free-symmetric-monoidal-category-on-a-presentation-generator. -/
@[simp]
lemma elt_associator_hom (X Y Z : BM M) : elt (α_ X Y Z).hom = 1 := rfl

/-- The inverse associator is the unit of `M`.

See more: Carqueville–Runkel, Introductory lectures on topological quantum field theory,
Definition 3.3 (p. 25).
Catalogue: qt-def-free-symmetric-monoidal-category-on-a-presentation-generator. -/
@[simp]
lemma elt_associator_inv (X Y Z : BM M) : elt (α_ X Y Z).inv = 1 := rfl

/-- The left unitor is the unit of `M`.

See more: Carqueville–Runkel, Introductory lectures on topological quantum field theory,
Definition 3.3 (p. 25).
Catalogue: qt-def-free-symmetric-monoidal-category-on-a-presentation-generator. -/
@[simp]
lemma elt_leftUnitor_hom (X : BM M) : elt (λ_ X).hom = 1 := rfl

/-- The right unitor is the unit of `M`.

See more: Carqueville–Runkel, Introductory lectures on topological quantum field theory,
Definition 3.3 (p. 25).
Catalogue: qt-def-free-symmetric-monoidal-category-on-a-presentation-generator. -/
@[simp]
lemma elt_rightUnitor_hom (X : BM M) : elt (ρ_ X).hom = 1 := rfl

/-- `B M` is symmetric monoidal, with identity braiding (`M` is commutative).

See more: Carqueville–Runkel, Introductory lectures on topological quantum field theory,
Definition 3.3 (p. 25).
Catalogue: qt-def-free-symmetric-monoidal-category-on-a-presentation-generator. -/
instance : SymmetricCategory (BM M) where
  braiding _ _ := oneIso _ _
  braiding_naturality_right _ _ _ _ := hom_ext (by simp)
  braiding_naturality_left _ _ := hom_ext (by simp)
  hexagon_forward _ _ _ := hom_ext (by simp)
  hexagon_reverse _ _ _ := hom_ext (by simp)
  symmetry _ _ := hom_ext (by simp)

/-- The braiding is the unit of `M`.

See more: Carqueville–Runkel, Introductory lectures on topological quantum field theory,
Definition 3.3 (p. 25).
Catalogue: qt-def-free-symmetric-monoidal-category-on-a-presentation-generator. -/
@[simp]
lemma elt_braiding_hom (X Y : BM M) : elt (β_ X Y).hom = 1 := rfl

end BM

/-- `B(ℤ/2)`: one object, the morphisms the residues mod `2`, composition and tensor product
both addition.

See more: Carqueville–Runkel, Introductory lectures on topological quantum field theory,
Definition 3.3 (p. 25).
Catalogue: qt-def-free-symmetric-monoidal-category-on-a-presentation-generator. -/
abbrev BZ2 : Type := BM (Multiplicative (ZMod 2))

/-- The generating morphism of `B(ℤ/2)`: the residue `1`.

See more: Carqueville–Runkel, Introductory lectures on topological quantum field theory,
Definition 3.3 (p. 25).
Catalogue: qt-def-free-symmetric-monoidal-category-on-a-presentation-generator. -/
abbrev genZ2 : (BM.pt : BZ2) ⟶ BM.pt := BM.hom (Multiplicative.ofAdd 1)

/-- Non-degeneracy of the base: the generating morphism of `B(ℤ/2)` is not the identity.
See more: Carqueville–Runkel, Introductory lectures on topological quantum field theory,
Definition 3.3 (p. 25).
Catalogue: qt-def-free-symmetric-monoidal-category-on-a-presentation-generator. -/
theorem genZ2_ne_id : genZ2 ≠ 𝟙 _ := fun h =>
  absurd (congrArg BM.elt h) (by decide)

/-- The identity symmetric monoidal functor.

See more: Carqueville–Runkel, Introductory lectures on topological quantum field theory,
Definition 3.3 (p. 25).
Catalogue: qt-def-free-symmetric-monoidal-category-on-a-presentation-generator. -/
def idSBF (D : Type*) [Category D] [MonoidalCategory D] [BraidedCategory D] :
    StrongBraidedFunctor D D :=
  ⟨{ toFunctor := 𝟭 D }, show IsIso (𝟙 _) from inferInstance,
    fun _ _ => show IsIso (𝟙 _) from inferInstance⟩

section Triv

variable (M N : Type) [CommMonoid M] [CommMonoid N]

/-- The functor `B M ⥤ B N` sending every morphism to the identity.

See more: Carqueville–Runkel, Introductory lectures on topological quantum field theory,
Definition 3.3 (p. 25).
Catalogue: qt-def-free-symmetric-monoidal-category-on-a-presentation-generator. -/
abbrev trivFun : BM M ⥤ BM N :=
  { obj := fun _ => BM.pt
    map := fun _ => 𝟙 _
    map_comp := fun _ _ => (Category.comp_id _).symm }

/-- `trivFun` is monoidal, with identity structure maps.

See more: Carqueville–Runkel, Introductory lectures on topological quantum field theory,
Definition 3.3 (p. 25).
Catalogue: qt-def-free-symmetric-monoidal-category-on-a-presentation-generator. -/
def trivCoreMonoidal : (trivFun M N).CoreMonoidal where
  εIso := BM.oneIso _ _
  μIso _ _ := BM.oneIso _ _
  μIso_hom_natural_left _ _ := BM.hom_ext (by simp)
  μIso_hom_natural_right _ _ := BM.hom_ext (by simp)
  associativity _ _ _ := BM.hom_ext (by simp)
  left_unitality _ := BM.hom_ext (by simp)
  right_unitality _ := BM.hom_ext (by simp)

/-- `trivFun` is braided (symmetric) monoidal.

See more: Carqueville–Runkel, Introductory lectures on topological quantum field theory,
Definition 3.3 (p. 25).
Catalogue: qt-def-free-symmetric-monoidal-category-on-a-presentation-generator. -/
instance : (trivFun M N).Braided :=
  { (trivCoreMonoidal M N).toMonoidal with braided := fun _ _ => rfl }

/-- The trivial symmetric monoidal functor `B M ⥤ B N`.

See more: Carqueville–Runkel, Introductory lectures on topological quantum field theory,
Definition 3.3 (p. 25).
Catalogue: qt-def-free-symmetric-monoidal-category-on-a-presentation-generator. -/
def trivSBF : StrongBraidedFunctor (BM M) (BM N) :=
  ⟨LaxBraidedFunctor.of (trivFun M N), show IsIso (BM.oneIso _ _).hom from inferInstance,
    fun _ _ => show IsIso (BM.oneIso _ _).hom from inferInstance⟩

end Triv

/-- There is no monoidal transformation from the identity of `B(ℤ/2)` to the trivial functor:
naturality at the generator would force it to be the identity.
See more: Carqueville–Runkel, Introductory lectures on topological quantum field theory,
Definition 3.3 (p. 25).
Catalogue: qt-def-free-symmetric-monoidal-category-on-a-presentation-generator. -/
theorem isEmpty_hom_idSBF_trivSBF :
    IsEmpty (idSBF BZ2 ⟶ trivSBF (Multiplicative (ZMod 2)) (Multiplicative (ZMod 2))) := by
  refine ⟨fun θ => ?_⟩
  have h := congrArg BM.elt ((StrongBraidedFunctor.toNatTrans θ).naturality genZ2)
  change BM.elt ((StrongBraidedFunctor.toNatTrans θ).app BM.pt) * Multiplicative.ofAdd 1 =
    1 * BM.elt ((StrongBraidedFunctor.toNatTrans θ).app BM.pt) at h
  rw [one_mul, mul_eq_left] at h
  exact absurd h (by decide)

/-- `B(ℕ, +)`: one object, the morphisms the natural numbers, composition and tensor product
both addition.

See more: Carqueville–Runkel, Introductory lectures on topological quantum field theory,
Definition 3.3 (p. 25).
Catalogue: qt-def-free-symmetric-monoidal-category-on-a-presentation-generator. -/
abbrev BN : Type := BM (Multiplicative ℕ)

/-- Every functor `B(ℤ/2) ⥤ B(ℕ, +)` sends every morphism to `0`: its value `n` at a residue `m`
satisfies `n + n = 0`, since `m + m = 0`.

See more: Carqueville–Runkel, Introductory lectures on topological quantum field theory,
Definition 3.3 (p. 25).
Catalogue: qt-def-free-symmetric-monoidal-category-on-a-presentation-generator. -/
lemma elt_map_bZ2_bN (Φ : BZ2 ⥤ BN) {X Y : BZ2} (m : X ⟶ Y) : BM.elt (Φ.map m) = 1 := by
  let m' : Y ⟶ X := m
  have hm : m ≫ m' = 𝟙 X := BM.hom_ext (by
    change BM.elt m * BM.elt m = 1
    rw [← ofAdd_toAdd (BM.elt m), ← ofAdd_add, ← ofAdd_zero]
    exact congrArg Multiplicative.ofAdd ((by decide : ∀ z : ZMod 2, z + z = 0) _))
  have h := congrArg BM.elt (Φ.map_comp m m')
  rw [hm, Φ.map_id, BM.elt_id, BM.elt_comp] at h
  have h' := congrArg Multiplicative.toAdd h
  rw [toAdd_mul, toAdd_one] at h'
  have h0 : Multiplicative.toAdd (BM.elt (Φ.map m)) = 0 := by omega
  rw [← ofAdd_toAdd (BM.elt (Φ.map m)), h0, ofAdd_zero]

/-- The source's assumption fails at `F₁ = B(ℤ/2)`: it is `F(G₀, G₁)` for no `G₀`, `G₁`. For
every symmetric monoidal `F₀` free on a set `G₀`, every `G₁`, `s`, `t`, every symmetric monoidal
`J : F₀ ⥤ B(ℤ/2)` and every `j`, `B(ℤ/2)` is not free on the graph (tested against targets in the
universes `(0, 0)`). With a generating morphism `f`, the object of `F^{G₀,G₁}(B(ℕ, +))` sending
`f` to `1` is not a restriction (every functor `B(ℤ/2) ⥤ B(ℕ, +)` sends `j f` to `0`); with none,
the identity and the trivial functor of `B(ℤ/2)` would be joined by a transformation.
See more: Carqueville–Runkel, Introductory lectures on topological quantum field theory,
Definition 3.3 (p. 25).
Catalogue: qt-def-free-symmetric-monoidal-category-on-a-presentation-generator. -/
theorem not_isFreeSymmetricMonoidalOnGraph_bZ2 {G₀ : Type*} {F₀ : Type*} [Category F₀]
    [MonoidalCategory F₀] [SymmetricCategory F₀] {ι : Discrete G₀ ⥤ F₀}
    (hF₀ : IsFreeSymmetricMonoidal.{_, _, _, 0, 0} G₀ F₀ ι) {G₁ : Type*} {s t : G₁ → F₀}
    (J : F₀ ⥤ BZ2) [J.Braided] (j : ∀ f, J.obj (s f) ⟶ J.obj (t f)) :
    ¬ IsFreeSymmetricMonoidalOnGraph.{_, _, _, _, _, 0, 0} J j := fun h => by
  rcases isEmpty_or_nonempty G₁ with hG | hne
  · have := hF₀.universal BZ2
    have := h.universal BZ2
    let RF := StrongBraidedFunctor.restrict (C := BZ2) ι
    let P := StrongBraidedFunctor.precomp (C := BZ2) J
    let T := trivSBF (Multiplicative (ZMod 2)) (Multiplicative (ZMod 2))
    let α : RF.obj (P.obj (idSBF BZ2)) ⟶ RF.obj (P.obj T) :=
      Discrete.natTrans fun _ => BM.hom 1
    let R := StrongBraidedFunctor.graphRestrict (C := BZ2) (s := s) (t := t) J j
    let γ : R.obj (idSBF BZ2) ⟶ R.obj T := ⟨RF.preimage α, fun f => isEmptyElim f⟩
    exact isEmpty_hom_idSBF_trivSBF.false (R.preimage γ)
  · obtain ⟨f₀⟩ := hne
    have := h.universal BN
    let T := trivSBF (Multiplicative (ZMod 2)) (Multiplicative ℕ)
    let P : GraphModel s t BN :=
      ⟨(StrongBraidedFunctor.precomp J).obj T, fun _ => BM.hom (Multiplicative.ofAdd 1)⟩
    let R := StrongBraidedFunctor.graphRestrict (C := BN) (s := s) (t := t) J j
    let e : R.obj (R.objPreimage P) ≅ P := R.objObjPreimageIso P
    have hc := congrArg BM.elt (e.hom.natTrans_comm f₀)
    have hi : BM.elt ((StrongBraidedFunctor.toNatTrans e.inv.nat).app (t f₀)) *
        BM.elt ((StrongBraidedFunctor.toNatTrans e.hom.nat).app (t f₀)) = 1 :=
      congrArg (fun φ : R.obj (R.objPreimage P) ⟶ R.obj (R.objPreimage P) =>
        BM.elt ((StrongBraidedFunctor.toNatTrans φ.nat).app (t f₀))) e.hom_inv_id
    have hg : BM.elt ((R.obj (R.objPreimage P)).gen f₀) = 1 :=
      elt_map_bZ2_bN (R.objPreimage P).obj.toFunctor (j f₀)
    have hP : BM.elt (P.gen f₀) = Multiplicative.ofAdd 1 := rfl
    rw [BM.elt_comp, BM.elt_comp, hg, mul_one, hP] at hc
    have h1 := congrArg Multiplicative.toAdd hc
    have h2 := congrArg Multiplicative.toAdd hi
    simp only [toAdd_mul, toAdd_ofAdd, toAdd_one] at h1 h2
    omega

section IdPrecomp

variable {F₁ : Type*} [Category F₁] [MonoidalCategory F₁] [SymmetricCategory F₁]
  {C : Type*} [Category C] [MonoidalCategory C] [SymmetricCategory C]

/-- A morphism between precomposites with `𝟭` is a morphism between the functors themselves.

See more: Carqueville–Runkel, Introductory lectures on topological quantum field theory,
Definition 3.3 (p. 25).
Catalogue: qt-def-free-symmetric-monoidal-category-on-a-presentation-generator. -/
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

See more: Carqueville–Runkel, Introductory lectures on topological quantum field theory,
Definition 3.3 (p. 25).
Catalogue: qt-def-free-symmetric-monoidal-category-on-a-presentation-generator. -/
lemma precomp_id_map_preimage {Φ Ψ : StrongBraidedFunctor F₁ C}
    (θ : (StrongBraidedFunctor.precomp (𝟭 F₁)).obj Φ ⟶
      (StrongBraidedFunctor.precomp (𝟭 F₁)).obj Ψ) :
    (StrongBraidedFunctor.precomp (𝟭 F₁)).map (precompIdPreimage θ) = θ := by
  ext; rfl

/-- Precomposition with `𝟭` is injective on morphisms.

See more: Carqueville–Runkel, Introductory lectures on topological quantum field theory,
Definition 3.3 (p. 25).
Catalogue: qt-def-free-symmetric-monoidal-category-on-a-presentation-generator. -/
lemma precomp_id_map_injective {Φ Ψ : StrongBraidedFunctor F₁ C} {θ θ' : Φ ⟶ Ψ}
    (h : (StrongBraidedFunctor.precomp (𝟭 F₁)).map θ =
      (StrongBraidedFunctor.precomp (𝟭 F₁)).map θ') : θ = θ' := by
  ext X
  have := congrArg (fun φ => (StrongBraidedFunctor.toNatTrans φ).app X) h
  exact this

/-- Precomposition with `𝟭` returns the functor, up to the identity components.

See more: Carqueville–Runkel, Introductory lectures on topological quantum field theory,
Definition 3.3 (p. 25).
Catalogue: qt-def-free-symmetric-monoidal-category-on-a-presentation-generator. -/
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

/-- The relation `f ∘ f = id` on `B(ℤ/2)`: the pairs whose first member is `g ∘ g` for the
generator `g` and whose second is an identity. It already holds in `B(ℤ/2)`.

See more: Carqueville–Runkel, Introductory lectures on topological quantum field theory,
Definition 3.3 (p. 25).
Catalogue: qt-def-free-symmetric-monoidal-category-on-a-presentation-generator. -/
def relZ2 : HomRel BZ2 := fun _ _ f₁ f₂ =>
  BM.elt f₁ = BM.elt (genZ2 ≫ genZ2) ∧ BM.elt f₂ = 1

/-- The relation `relZ2` relates `g ∘ g` to the identity: it is not empty.
See more: Carqueville–Runkel, Introductory lectures on topological quantum field theory,
Definition 3.3 (p. 25).
Catalogue: qt-def-free-symmetric-monoidal-category-on-a-presentation-generator. -/
theorem relZ2_genZ2_comp_genZ2 : relZ2 (genZ2 ≫ genZ2) (𝟙 _) :=
  ⟨rfl, rfl⟩

/-- Related pairs of `relZ2` are equal morphisms of `B(ℤ/2)`.

See more: Carqueville–Runkel, Introductory lectures on topological quantum field theory,
Definition 3.3 (p. 25).
Catalogue: qt-def-free-symmetric-monoidal-category-on-a-presentation-generator. -/
lemma relZ2_eq ⦃X Y : BZ2⦄ (f₁ f₂ : X ⟶ Y) (h : relZ2 f₁ f₂) : f₁ = f₂ :=
  BM.hom_ext (h.1.trans ((by decide : BM.elt (genZ2 ≫ genZ2) = 1).trans h.2.symm))

/-- The declaration holds at `F₁ = B(ℤ/2)`, which is `F(G₀, G₁)` for no `G₀`, `G₁`: `B(ℤ/2)` is
free symmetric monoidal on the presentation `(B(ℤ/2), f ∘ f = id)` via `𝟭`, for targets in the
universes `(0, 0)` (degenerate in the relations: the one relation already holds in `F₁`, so
`𝟭` identifies nothing).
See more: Carqueville–Runkel, Introductory lectures on topological quantum field theory,
Definition 3.3 (p. 25).
Catalogue: qt-def-free-symmetric-monoidal-category-on-a-presentation-generator. -/
theorem isFreeSymmetricMonoidalOnPresentation_bZ2 :
    IsFreeSymmetricMonoidalOnPresentation.{0, 0, 0, 0, 0, 0} relZ2 (𝟭 BZ2) where
  map_rel := relZ2_eq
  universal C _ _ _ := by
    let L := ObjectProperty.lift (StrongBraidedFunctor.respectsRel (C := C) relZ2)
      (StrongBraidedFunctor.precomp (𝟭 BZ2)) fun Φ _ _ f₁ f₂ h =>
        congrArg (fun g => Φ.obj.map g) (relZ2_eq f₁ f₂ h)
    have : L.Faithful := ⟨fun h => precomp_id_map_injective (congrArg (·.hom) h)⟩
    have : L.Full := ⟨fun θ => ⟨precompIdPreimage θ.hom, by ext; rfl⟩⟩
    have : L.EssSurj := ⟨fun Φ => ⟨Φ.obj, ⟨ObjectProperty.isoMk _ (precompIdIso Φ.obj)⟩⟩⟩
    exact { }

section Unit

universe v' u'

variable {C : Type u'} [Category.{v'} C] [MonoidalCategory C]

/-- Endomorphisms of the unit act alike on the two sides of `λ_ (𝟙_ C)`.

See more: Carqueville–Runkel, Introductory lectures on topological quantum field theory,
Definition 3.3 (p. 25).
Catalogue: qt-def-free-symmetric-monoidal-category-on-a-presentation-generator. -/
lemma whiskerRight_leftUnitor (g : 𝟙_ C ⟶ 𝟙_ C) :
    g ▷ 𝟙_ C ≫ (λ_ (𝟙_ C)).hom = (λ_ (𝟙_ C)).hom ≫ g := by
  rw [unitors_equal, rightUnitor_naturality]

/-- The associativity constraint of `λ_ (𝟙_ C)` as a multiplication on `𝟙_ C`.

See more: Carqueville–Runkel, Introductory lectures on topological quantum field theory,
Definition 3.3 (p. 25).
Catalogue: qt-def-free-symmetric-monoidal-category-on-a-presentation-generator. -/
lemma leftUnitor_unit_assoc :
    (λ_ (𝟙_ C)).hom ▷ 𝟙_ C ≫ (λ_ (𝟙_ C)).hom ≫ 𝟙 _ =
      (α_ (𝟙_ C) (𝟙_ C) (𝟙_ C)).hom ≫ 𝟙_ C ◁ (λ_ (𝟙_ C)).hom ≫ (λ_ (𝟙_ C)).hom := by
  rw [Category.comp_id]
  monoidal_coherence

/-- The left unit law of `λ_ (𝟙_ C)` as a multiplication on `𝟙_ C`.

See more: Carqueville–Runkel, Introductory lectures on topological quantum field theory,
Definition 3.3 (p. 25).
Catalogue: qt-def-free-symmetric-monoidal-category-on-a-presentation-generator. -/
lemma leftUnitor_unit_left :
    (λ_ (𝟙_ C)).hom = 𝟙 (𝟙_ C) ▷ 𝟙_ C ≫ (λ_ (𝟙_ C)).hom ≫ 𝟙 _ := by
  simp

/-- The right unit law of `λ_ (𝟙_ C)` as a multiplication on `𝟙_ C`.

See more: Carqueville–Runkel, Introductory lectures on topological quantum field theory,
Definition 3.3 (p. 25).
Catalogue: qt-def-free-symmetric-monoidal-category-on-a-presentation-generator. -/
lemma leftUnitor_unit_right :
    (ρ_ (𝟙_ C)).hom = 𝟙_ C ◁ 𝟙 (𝟙_ C) ≫ (λ_ (𝟙_ C)).hom ≫ 𝟙 _ := by
  simp [unitors_equal]

/-- The braiding of `𝟙_ C` with itself is invisible after `λ_ (𝟙_ C)`.

See more: Carqueville–Runkel, Introductory lectures on topological quantum field theory,
Definition 3.3 (p. 25).
Catalogue: qt-def-free-symmetric-monoidal-category-on-a-presentation-generator. -/
lemma leftUnitor_unit_braiding [BraidedCategory C] :
    (λ_ (𝟙_ C)).hom ≫ 𝟙 _ = (β_ (𝟙_ C) (𝟙_ C)).hom ≫ (λ_ (𝟙_ C)).hom := by
  rw [Category.comp_id, braiding_leftUnitor, unitors_equal]

/-- The unit map of a lax monoidal functor intertwines `λ_ (𝟙_ C)` with its `μ` at the unit.

See more: Carqueville–Runkel, Introductory lectures on topological quantum field theory,
Definition 3.3 (p. 25).
Catalogue: qt-def-free-symmetric-monoidal-category-on-a-presentation-generator. -/
lemma leftUnitor_ε {F : Type*} [Category F] [MonoidalCategory F] (Θ : F ⥤ C) [Θ.LaxMonoidal] :
    (λ_ (𝟙_ C)).hom ≫ ε Θ = (ε Θ ⊗ₘ ε Θ) ≫ μ Θ (𝟙_ F) (𝟙_ F) ≫ Θ.map (λ_ (𝟙_ F)).hom := by
  rw [tensorHom_def', Category.assoc, ← left_unitality, leftUnitor_naturality]

end Unit

section FromEnd

universe v' u'

variable {M : Type} [CommMonoid M] {C : Type u'} [Category.{v'} C] [MonoidalCategory C]

/-- The functor `B M ⥤ C` at the unit object of `C`, given by a monoid map `M → End (𝟙_ C)`.

See more: Carqueville–Runkel, Introductory lectures on topological quantum field theory,
Definition 3.3 (p. 25).
Catalogue: qt-def-free-symmetric-monoidal-category-on-a-presentation-generator. -/
abbrev unitFunctor (φ : M →* End (𝟙_ C)) : BM M ⥤ C :=
  { obj := fun _ => 𝟙_ C
    map := fun f => φ (BM.elt f)
    map_id := fun _ => map_one φ
    map_comp := fun f g => by rw [BM.elt_comp, map_mul, End.mul_def] }

/-- `unitFunctor φ` sends a morphism to the image of its element under `φ`.

See more: Carqueville–Runkel, Introductory lectures on topological quantum field theory,
Definition 3.3 (p. 25).
Catalogue: qt-def-free-symmetric-monoidal-category-on-a-presentation-generator. -/
lemma unitFunctor_map (φ : M →* End (𝟙_ C)) {X Y : BM M} (f : X ⟶ Y) :
    (unitFunctor φ).map f = φ (BM.elt f) := rfl

/-- `unitFunctor φ` sends a morphism whose element is `1` to the identity.

See more: Carqueville–Runkel, Introductory lectures on topological quantum field theory,
Definition 3.3 (p. 25).
Catalogue: qt-def-free-symmetric-monoidal-category-on-a-presentation-generator. -/
lemma unitFunctor_map_eq_id (φ : M →* End (𝟙_ C)) {X Y : BM M} (f : X ⟶ Y)
    (hf : BM.elt f = 1) : (unitFunctor φ).map f = 𝟙 (𝟙_ C) := by
  rw [unitFunctor_map, hf, map_one, End.one_def]

variable [SymmetricCategory C]

/-- `unitFunctor φ` is lax braided monoidal, with `ε = 𝟙` and `μ = λ_ (𝟙_ C)`.

See more: Carqueville–Runkel, Introductory lectures on topological quantum field theory,
Definition 3.3 (p. 25).
Catalogue: qt-def-free-symmetric-monoidal-category-on-a-presentation-generator. -/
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

See more: Carqueville–Runkel, Introductory lectures on topological quantum field theory,
Definition 3.3 (p. 25).
Catalogue: qt-def-free-symmetric-monoidal-category-on-a-presentation-generator. -/
def unitSBF (φ : M →* End (𝟙_ C)) : StrongBraidedFunctor (BM M) C :=
  ⟨LaxBraidedFunctor.of (unitFunctor φ), show IsIso (𝟙 _) from inferInstance,
    fun _ _ => show IsIso (λ_ (𝟙_ C)).hom from inferInstance⟩

end FromEnd

section Z4

universe v' u'

/-- `B(ℤ/4)`: one object, the morphisms the residues mod `4`, composition and tensor product
both addition.

See more: Carqueville–Runkel, Introductory lectures on topological quantum field theory,
Definition 3.3 (p. 25).
Catalogue: qt-def-free-symmetric-monoidal-category-on-a-presentation-generator. -/
abbrev BZ4 : Type := BM (Multiplicative (ZMod 4))

/-- The residue of `n` as an endomorphism of the object of `B(ℤ/4)`.

See more: Carqueville–Runkel, Introductory lectures on topological quantum field theory,
Definition 3.3 (p. 25).
Catalogue: qt-def-free-symmetric-monoidal-category-on-a-presentation-generator. -/
abbrev homZ4 (n : ℕ) : (BM.pt : BZ4) ⟶ BM.pt := BM.hom (Multiplicative.ofAdd (n : ZMod 4))

/-- Reduction mod `2`, as a monoid map `(ℤ/4, +) → (ℤ/2, +)`.

See more: Carqueville–Runkel, Introductory lectures on topological quantum field theory,
Definition 3.3 (p. 25).
Catalogue: qt-def-free-symmetric-monoidal-category-on-a-presentation-generator. -/
def red4 : Multiplicative (ZMod 4) →* Multiplicative (ZMod 2) :=
  AddMonoidHom.toMultiplicative (ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2)).toAddMonoidHom

/-- Reduction sends the residue of `n` mod `4` to its residue mod `2`.

See more: Carqueville–Runkel, Introductory lectures on topological quantum field theory,
Definition 3.3 (p. 25).
Catalogue: qt-def-free-symmetric-monoidal-category-on-a-presentation-generator. -/
lemma red4_ofAdd (n : ℕ) :
    red4 (Multiplicative.ofAdd (n : ZMod 4)) = Multiplicative.ofAdd (n : ZMod 2) :=
  congrArg Multiplicative.ofAdd (map_natCast (ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2)) n)

/-- The reduction functor `S : B(ℤ/4) ⥤ B(ℤ/2)`.

See more: Carqueville–Runkel, Introductory lectures on topological quantum field theory,
Definition 3.3 (p. 25).
Catalogue: qt-def-free-symmetric-monoidal-category-on-a-presentation-generator. -/
abbrev sZ4 : BZ4 ⥤ BZ2 :=
  { obj := fun _ => BM.pt
    map := fun f => BM.hom (red4 (BM.elt f))
    map_id := fun _ => map_one red4
    map_comp := fun f g => map_mul red4 (BM.elt g) (BM.elt f) }

/-- `S` reduces the element mod `2`.

See more: Carqueville–Runkel, Introductory lectures on topological quantum field theory,
Definition 3.3 (p. 25).
Catalogue: qt-def-free-symmetric-monoidal-category-on-a-presentation-generator. -/
@[simp]
lemma elt_sZ4_map {X Y : BZ4} (f : X ⟶ Y) : BM.elt (sZ4.map f) = red4 (BM.elt f) := rfl

/-- `sZ4` is monoidal, with identity structure maps.

See more: Carqueville–Runkel, Introductory lectures on topological quantum field theory,
Definition 3.3 (p. 25).
Catalogue: qt-def-free-symmetric-monoidal-category-on-a-presentation-generator. -/
def sZ4CoreMonoidal : sZ4.CoreMonoidal where
  εIso := BM.oneIso _ _
  μIso _ _ := BM.oneIso _ _
  μIso_hom_natural_left _ _ := BM.hom_ext (by simp)
  μIso_hom_natural_right _ _ := BM.hom_ext (by simp)
  associativity _ _ _ := BM.hom_ext (by simp)
  left_unitality _ := BM.hom_ext (by simp)
  right_unitality _ := BM.hom_ext (by simp)

/-- `sZ4` is braided (symmetric) monoidal.

See more: Carqueville–Runkel, Introductory lectures on topological quantum field theory,
Definition 3.3 (p. 25).
Catalogue: qt-def-free-symmetric-monoidal-category-on-a-presentation-generator. -/
instance : sZ4.Braided :=
  { sZ4CoreMonoidal.toMonoidal with braided := fun _ _ => BM.hom_ext (by simp; rfl) }

/-- The relation `G₂ = {(2, 0)}` on `B(ℤ/4)`: the pair `(f ∘ f, id)` for the generator `f = 1`.

See more: Carqueville–Runkel, Introductory lectures on topological quantum field theory,
Definition 3.3 (p. 25).
Catalogue: qt-def-free-symmetric-monoidal-category-on-a-presentation-generator. -/
def relZ4 : HomRel BZ4 := fun _ _ f₁ f₂ =>
  BM.elt f₁ = Multiplicative.ofAdd 2 ∧ BM.elt f₂ = Multiplicative.ofAdd 0

/-- Non-degeneracy: the relation relates two distinct morphisms of `B(ℤ/4)`, `2 ≠ 0`.
See more: Carqueville–Runkel, Introductory lectures on topological quantum field theory,
Definition 3.3 (p. 25).
Catalogue: qt-def-free-symmetric-monoidal-category-on-a-presentation-generator. -/
theorem relZ4_two_zero : relZ4 (homZ4 2) (homZ4 0) ∧ homZ4 2 ≠ homZ4 0 :=
  ⟨⟨rfl, rfl⟩, fun h => absurd (congrArg BM.elt h) (by decide)⟩

/-- Non-degeneracy: `S` does not collapse the generator, `S 1 ≠ id` in `B(ℤ/2)`.
See more: Carqueville–Runkel, Introductory lectures on topological quantum field theory,
Definition 3.3 (p. 25).
Catalogue: qt-def-free-symmetric-monoidal-category-on-a-presentation-generator. -/
theorem sZ4_map_homZ4_one_ne_id : sZ4.map (homZ4 1) ≠ 𝟙 _ := fun h =>
  absurd (congrArg BM.elt h) (by decide)

/-- `S` identifies each related pair.

See more: Carqueville–Runkel, Introductory lectures on topological quantum field theory,
Definition 3.3 (p. 25).
Catalogue: qt-def-free-symmetric-monoidal-category-on-a-presentation-generator. -/
theorem sZ4_map_rel ⦃X Y : BZ4⦄ (f₁ f₂ : X ⟶ Y) (h : relZ4 f₁ f₂) : sZ4.map f₁ = sZ4.map f₂ :=
  BM.hom_ext (by rw [elt_sZ4_map, elt_sZ4_map, h.1, h.2]; decide)

variable {C : Type u'} [Category.{v'} C] [MonoidalCategory C] [SymmetricCategory C]

omit [MonoidalCategory C] [SymmetricCategory C] in
/-- A functor out of `B(ℤ/4)` sends `n + 1` to the composite of its values at `1` and `n`.

See more: Carqueville–Runkel, Introductory lectures on topological quantum field theory,
Definition 3.3 (p. 25).
Catalogue: qt-def-free-symmetric-monoidal-category-on-a-presentation-generator. -/
lemma map_homZ4_succ (Φ : BZ4 ⥤ C) (n : ℕ) :
    Φ.map (homZ4 (n + 1)) = Φ.map (homZ4 1) ≫ Φ.map (homZ4 n) := by
  rw [← Φ.map_comp]
  congr 1
  apply BM.hom_ext
  rw [BM.elt_comp, BM.elt_hom, BM.elt_hom, BM.elt_hom, ← ofAdd_add, Nat.cast_succ, Nat.cast_one]

/-- The generator of a symmetric monoidal functor out of `B(ℤ/4)`, carried to `𝟙_ C`.

See more: Carqueville–Runkel, Introductory lectures on topological quantum field theory,
Definition 3.3 (p. 25).
Catalogue: qt-def-free-symmetric-monoidal-category-on-a-presentation-generator. -/
noncomputable def genEndZ4 (Φ : StrongBraidedFunctor BZ4 C) : End (𝟙_ C) :=
  haveI := Φ.property.1
  ε Φ.obj.toFunctor ≫ Φ.obj.map (homZ4 1) ≫ inv (ε Φ.obj.toFunctor)

/-- `genEndZ4 Φ ^ n` is the value of `Φ` at the residue of `n`, carried to `𝟙_ C`.

See more: Carqueville–Runkel, Introductory lectures on topological quantum field theory,
Definition 3.3 (p. 25).
Catalogue: qt-def-free-symmetric-monoidal-category-on-a-presentation-generator. -/
lemma genEndZ4_pow (Φ : StrongBraidedFunctor BZ4 C) (n : ℕ) :
    (genEndZ4 Φ ^ n : End (𝟙_ C)) ≫ ε Φ.obj.toFunctor =
      ε Φ.obj.toFunctor ≫ Φ.obj.map (homZ4 n) := by
  have := Φ.property.1
  induction n with
  | zero =>
    have h₀ : Φ.obj.map (homZ4 0) = 𝟙 _ := Φ.obj.toFunctor.map_id _
    rw [h₀, pow_zero, End.one_def, Category.id_comp]
    exact (Category.comp_id _).symm
  | succ n ih =>
    rw [pow_succ, End.mul_def, Category.assoc, ih, map_homZ4_succ Φ.obj.toFunctor, genEndZ4]
    simp

/-- Over a functor that respects `relZ4`, the generator is an involution.

See more: Carqueville–Runkel, Introductory lectures on topological quantum field theory,
Definition 3.3 (p. 25).
Catalogue: qt-def-free-symmetric-monoidal-category-on-a-presentation-generator. -/
lemma genEndZ4_sq (Φ : StrongBraidedFunctor BZ4 C)
    (h : StrongBraidedFunctor.respectsRel relZ4 Φ) : genEndZ4 Φ ^ 2 = 1 := by
  have := Φ.property.1
  have h₂ := genEndZ4_pow Φ 2
  rw [h (homZ4 2) (homZ4 0) ⟨rfl, rfl⟩, show homZ4 0 = 𝟙 _ from rfl,
    Φ.obj.toFunctor.map_id] at h₂
  rw [End.one_def, ← cancel_mono (ε Φ.obj.toFunctor), h₂, Category.id_comp]
  exact Category.comp_id _

/-- The monoid map `(ℤ/2, +) → End (𝟙_ C)` of an involution `g`.

See more: Carqueville–Runkel, Introductory lectures on topological quantum field theory,
Definition 3.3 (p. 25).
Catalogue: qt-def-free-symmetric-monoidal-category-on-a-presentation-generator. -/
def z2Hom (g : End (𝟙_ C)) (hg : g ^ 2 = 1) : Multiplicative (ZMod 2) →* End (𝟙_ C) where
  toFun z := g ^ (Multiplicative.toAdd z).val
  map_one' := by simp
  map_mul' x y := by
    rw [toAdd_mul, ZMod.val_add, ← pow_eq_pow_mod _ hg, pow_add]

omit [SymmetricCategory C] in
/-- `z2Hom g` at the residue of `n` mod `2` is `g ^ n`.

See more: Carqueville–Runkel, Introductory lectures on topological quantum field theory,
Definition 3.3 (p. 25).
Catalogue: qt-def-free-symmetric-monoidal-category-on-a-presentation-generator. -/
lemma z2Hom_red4 (g : End (𝟙_ C)) (hg : g ^ 2 = 1) (n : ℕ) :
    z2Hom g hg (red4 (Multiplicative.ofAdd (n : ZMod 4))) = g ^ n := by
  rw [red4_ofAdd]
  change g ^ (n : ZMod 2).val = g ^ n
  rw [ZMod.val_natCast, ← pow_eq_pow_mod _ hg]

/-- A morphism of `B(ℤ/4)` is the residue of the value of its element.

See more: Carqueville–Runkel, Introductory lectures on topological quantum field theory,
Definition 3.3 (p. 25).
Catalogue: qt-def-free-symmetric-monoidal-category-on-a-presentation-generator. -/
lemma elt_eq_ofAdd_val {X Y : BZ4} (f : X ⟶ Y) :
    BM.elt f = Multiplicative.ofAdd ((Multiplicative.toAdd (BM.elt f)).val : ZMod 4) := by
  rw [ZMod.natCast_zmod_val, ofAdd_toAdd]

/-- The comparison functor `Fun^{⊗,sym}(B(ℤ/2), C) ⥤ F^{G₀,G₁,G₂}(C)` of the instance.

See more: Carqueville–Runkel, Introductory lectures on topological quantum field theory,
Definition 3.3 (p. 25).
Catalogue: qt-def-free-symmetric-monoidal-category-on-a-presentation-generator. -/
abbrev liftZ4 (C : Type u') [Category.{v'} C] [MonoidalCategory C] [SymmetricCategory C] :=
  ObjectProperty.lift (StrongBraidedFunctor.respectsRel (C := C) relZ4)
    (StrongBraidedFunctor.precomp sZ4) fun Φ _ _ f₁ f₂ h =>
      congrArg (fun g => Φ.obj.map g) (sZ4_map_rel f₁ f₂ h)

/-- Fullness: a morphism between restrictions to `B(ℤ/4)` lifts to `B(ℤ/2)`.

See more: Carqueville–Runkel, Introductory lectures on topological quantum field theory,
Definition 3.3 (p. 25).
Catalogue: qt-def-free-symmetric-monoidal-category-on-a-presentation-generator. -/
def liftZ4Preimage {Φ Ψ : StrongBraidedFunctor BZ2 C}
    (θ : (liftZ4 C).obj Φ ⟶ (liftZ4 C).obj Ψ) : Φ ⟶ Ψ := by
  let a : Φ.obj.obj BM.pt ⟶ Ψ.obj.obj BM.pt := (StrongBraidedFunctor.toNatTrans θ.hom).app BM.pt
  have key : ∀ m : Multiplicative (ZMod 2),
      Φ.obj.map (BM.hom m : (BM.pt : BZ2) ⟶ BM.pt) ≫ a = a ≫ Ψ.obj.map (BM.hom m) := by
    intro m
    have hm : red4 (Multiplicative.ofAdd ((Multiplicative.toAdd m).val : ZMod 4)) = m := by
      rw [red4_ofAdd, ZMod.natCast_zmod_val, ofAdd_toAdd]
    have := (StrongBraidedFunctor.toNatTrans θ.hom).naturality (homZ4 (Multiplicative.toAdd m).val)
    rw [← hm]
    exact this
  let η : Φ.obj.toFunctor ⟶ Ψ.obj.toFunctor :=
    { app := fun _ => a
      naturality := fun _ _ f => key (BM.elt f) }
  have hm := θ.hom.hom.hom.isMonoidal
  have hΦ : Φ.obj.map (ε sZ4) = 𝟙 (Φ.obj.obj (sZ4.obj (𝟙_ BZ4))) := Φ.obj.toFunctor.map_id _
  have hΨ : Ψ.obj.map (ε sZ4) = 𝟙 (Ψ.obj.obj (sZ4.obj (𝟙_ BZ4))) := Ψ.obj.toFunctor.map_id _
  have hΦ' : Φ.obj.map (μ sZ4 (𝟙_ BZ4) (𝟙_ BZ4)) =
      𝟙 (Φ.obj.obj (sZ4.obj (𝟙_ BZ4 ⊗ 𝟙_ BZ4))) := Φ.obj.toFunctor.map_id _
  have hΨ' : Ψ.obj.map (μ sZ4 (𝟙_ BZ4) (𝟙_ BZ4)) =
      𝟙 (Ψ.obj.obj (sZ4.obj (𝟙_ BZ4 ⊗ 𝟙_ BZ4))) := Ψ.obj.toFunctor.map_id _
  have e₁ : ε Φ.obj.toFunctor ≫ Φ.obj.map (ε sZ4) = ε Φ.obj.toFunctor := by
    rw [hΦ]; exact Category.comp_id _
  have e₂ : ε Ψ.obj.toFunctor ≫ Ψ.obj.map (ε sZ4) = ε Ψ.obj.toFunctor := by
    rw [hΨ]; exact Category.comp_id _
  have e₃ : μ Φ.obj.toFunctor BM.pt BM.pt ≫ Φ.obj.map (μ sZ4 (𝟙_ BZ4) (𝟙_ BZ4)) =
      μ Φ.obj.toFunctor BM.pt BM.pt := by
    rw [hΦ']; exact Category.comp_id _
  have e₄ : μ Ψ.obj.toFunctor BM.pt BM.pt ≫ Ψ.obj.map (μ sZ4 (𝟙_ BZ4) (𝟙_ BZ4)) =
      μ Ψ.obj.toFunctor BM.pt BM.pt := by
    rw [hΨ']; exact Category.comp_id _
  have : NatTrans.IsMonoidal η := by
    constructor
    · have h : (ε Φ.obj.toFunctor ≫ Φ.obj.map (ε sZ4)) ≫ a =
          ε Ψ.obj.toFunctor ≫ Ψ.obj.map (ε sZ4) := hm.unit
      rw [e₁, e₂] at h
      exact h
    · intro X Y
      have h : (μ Φ.obj.toFunctor BM.pt BM.pt ≫ Φ.obj.map (μ sZ4 (𝟙_ BZ4) (𝟙_ BZ4))) ≫ a =
          (a ⊗ₘ a) ≫ μ Ψ.obj.toFunctor BM.pt BM.pt ≫ Ψ.obj.map (μ sZ4 (𝟙_ BZ4) (𝟙_ BZ4)) :=
        hm.tensor (𝟙_ BZ4) (𝟙_ BZ4)
      rw [e₃, e₄] at h
      exact h
  exact ObjectProperty.homMk (LaxBraidedFunctor.homMk η)

/-- Essential surjectivity: the symmetric monoidal functor `B(ℤ/2) ⥤ C` at the unit sending the
residue `k` to the `k`-th power of the involution `genEndZ4 Φ`.

See more: Carqueville–Runkel, Introductory lectures on topological quantum field theory,
Definition 3.3 (p. 25).
Catalogue: qt-def-free-symmetric-monoidal-category-on-a-presentation-generator. -/
noncomputable def liftZ4Obj
    (Φ : (StrongBraidedFunctor.respectsRel (C := C) relZ4).FullSubcategory) :
    StrongBraidedFunctor BZ2 C :=
  unitSBF (z2Hom (genEndZ4 Φ.obj) (genEndZ4_sq Φ.obj Φ.property))

/-- The restriction of `liftZ4Obj Φ` is isomorphic to `Φ`, by `ε` of `Φ`.

See more: Carqueville–Runkel, Introductory lectures on topological quantum field theory,
Definition 3.3 (p. 25).
Catalogue: qt-def-free-symmetric-monoidal-category-on-a-presentation-generator. -/
noncomputable def liftZ4ObjIso
    (Φ : (StrongBraidedFunctor.respectsRel (C := C) relZ4).FullSubcategory) :
    (liftZ4 C).obj (liftZ4Obj Φ) ≅ Φ := by
  let hg := genEndZ4_sq Φ.obj Φ.property
  let ψ := z2Hom (genEndZ4 Φ.obj) hg
  let e : ∀ X : BZ4, (sZ4 ⋙ unitFunctor ψ).obj X ≅ Φ.obj.obj.obj X := fun _ =>
    @asIso _ _ _ _ (ε Φ.obj.obj.toFunctor) Φ.obj.property.1
  refine ObjectProperty.isoMk _ (ObjectProperty.isoMk _ (LaxBraidedFunctor.isoOfComponents e
    (fun {X Y} f => ?_) ?_ fun X Y => ?_))
  · have h := genEndZ4_pow Φ.obj (Multiplicative.toAdd (BM.elt f)).val
    rw [← z2Hom_red4 _ hg] at h
    change ψ (red4 (BM.elt f)) ≫ ε Φ.obj.obj.toFunctor =
      ε Φ.obj.obj.toFunctor ≫ Φ.obj.obj.map f
    have hf : f = homZ4 (Multiplicative.toAdd (BM.elt f)).val := BM.hom_ext (elt_eq_ofAdd_val f)
    rw [elt_eq_ofAdd_val f]
    conv_rhs => rw [hf]
    exact h
  · change (𝟙 _ ≫ (unitFunctor ψ).map (ε sZ4)) ≫ ε Φ.obj.obj.toFunctor =
      ε Φ.obj.obj.toFunctor
    rw [unitFunctor_map_eq_id ψ (ε sZ4) rfl]
    simp
  · change ((λ_ (𝟙_ C)).hom ≫ (unitFunctor ψ).map (μ sZ4 (𝟙_ BZ4) (𝟙_ BZ4))) ≫
      ε Φ.obj.obj.toFunctor = (ε Φ.obj.obj.toFunctor ⊗ₘ ε Φ.obj.obj.toFunctor) ≫
        μ Φ.obj.obj.toFunctor (𝟙_ BZ4) (𝟙_ BZ4)
    rw [unitFunctor_map_eq_id ψ (μ sZ4 (𝟙_ BZ4) (𝟙_ BZ4)) rfl, Category.comp_id]
    have hlu : Φ.obj.obj.map (λ_ (𝟙_ BZ4)).hom = 𝟙 (Φ.obj.obj.obj (𝟙_ BZ4)) :=
      Φ.obj.obj.toFunctor.map_id _
    have hlu' : μ Φ.obj.obj.toFunctor (𝟙_ BZ4) (𝟙_ BZ4) ≫ Φ.obj.obj.map (λ_ (𝟙_ BZ4)).hom =
        μ Φ.obj.obj.toFunctor (𝟙_ BZ4) (𝟙_ BZ4) := by
      rw [hlu]; exact Category.comp_id _
    have h := leftUnitor_ε Φ.obj.obj.toFunctor
    rw [hlu'] at h
    exact h

/-- The declaration holds, non-degenerately, at `F₁ = B(ℤ/4)`, which is `F(G₀, G₁)` for no `G₀`,
`G₁` (`not_isFreeSymmetricMonoidalOnGraph_bZ4`): `B(ℤ/2)` is the free symmetric monoidal
category on the presentation of `B(ℤ/4)` by the one relation `2 = 0` (that is, `f ∘ f = id` for
the generator `f = 1`), via the reduction `S : B(ℤ/4) ⥤ B(ℤ/2)`: for every symmetric monoidal
`C`, precomposition with `S` is an equivalence `Fun^{⊗,sym}(B(ℤ/2), C) ≌ F^{G₀,G₁,G₂}(C)`.
See more: Carqueville–Runkel, Introductory lectures on topological quantum field theory,
Definition 3.3 (p. 25).
Catalogue: qt-def-free-symmetric-monoidal-category-on-a-presentation-generator. -/
theorem isFreeSymmetricMonoidalOnPresentation_bZ4 :
    IsFreeSymmetricMonoidalOnPresentation.{0, 0, 0, 0, v', u'} relZ4 sZ4 where
  map_rel := sZ4_map_rel
  universal C _ _ _ := by
    let L := liftZ4 C
    have : L.Faithful := ⟨fun {Φ Ψ θ θ'} h => by
      have h' := congrArg (fun φ : L.obj Φ ⟶ L.obj Ψ =>
        (StrongBraidedFunctor.toNatTrans φ.hom).app BM.pt) h
      ext X
      exact h'⟩
    have : L.Full := ⟨fun θ => ⟨liftZ4Preimage θ, by ext; rfl⟩⟩
    have : L.EssSurj := ⟨fun Φ => ⟨liftZ4Obj Φ, ⟨liftZ4ObjIso Φ⟩⟩⟩
    exact { }

/-- There is no monoidal transformation from the identity of `B(ℤ/4)` to the trivial functor:
naturality at the generator would force it to be the identity.

See more: Carqueville–Runkel, Introductory lectures on topological quantum field theory,
Definition 3.3 (p. 25).
Catalogue: qt-def-free-symmetric-monoidal-category-on-a-presentation-generator. -/
theorem isEmpty_hom_idSBF_trivSBF_bZ4 :
    IsEmpty (idSBF BZ4 ⟶ trivSBF (Multiplicative (ZMod 4)) (Multiplicative (ZMod 4))) := by
  refine ⟨fun θ => ?_⟩
  have h := congrArg BM.elt ((StrongBraidedFunctor.toNatTrans θ).naturality (homZ4 1))
  change BM.elt ((StrongBraidedFunctor.toNatTrans θ).app BM.pt) *
      Multiplicative.ofAdd ((1 : ℕ) : ZMod 4) =
    1 * BM.elt ((StrongBraidedFunctor.toNatTrans θ).app BM.pt) at h
  rw [one_mul, mul_eq_left] at h
  exact absurd h (by decide)

/-- Every functor `B(ℤ/4) ⥤ B(ℕ, +)` sends every morphism to `0`: its value `n` at a residue `m`
satisfies `n + n + n + n = 0`, since `m + m + m + m = 0`.

See more: Carqueville–Runkel, Introductory lectures on topological quantum field theory,
Definition 3.3 (p. 25).
Catalogue: qt-def-free-symmetric-monoidal-category-on-a-presentation-generator. -/
lemma elt_map_bZ4_bN (Φ : BZ4 ⥤ BN) {X Y : BZ4} (m : X ⟶ Y) : BM.elt (Φ.map m) = 1 := by
  let m' : Y ⟶ X := m
  have hm : m ≫ m' ≫ m ≫ m' = 𝟙 X := BM.hom_ext (by
    change BM.elt m * BM.elt m * BM.elt m * BM.elt m = 1
    rw [← ofAdd_toAdd (BM.elt m), ← ofAdd_add, ← ofAdd_add, ← ofAdd_add, ← ofAdd_zero]
    exact congrArg Multiplicative.ofAdd ((by decide : ∀ z : ZMod 4, z + z + z + z = 0) _))
  have h := congrArg BM.elt (congrArg Φ.map hm)
  rw [Φ.map_comp, Φ.map_comp, Φ.map_comp, Φ.map_id, BM.elt_id, BM.elt_comp, BM.elt_comp,
    BM.elt_comp] at h
  have h' := congrArg Multiplicative.toAdd h
  rw [toAdd_mul, toAdd_mul, toAdd_mul, toAdd_one] at h'
  have h0 : Multiplicative.toAdd (BM.elt (Φ.map m)) = 0 := by omega
  rw [← ofAdd_toAdd (BM.elt (Φ.map m)), h0, ofAdd_zero]

/-- The source's assumption fails at `F₁ = B(ℤ/4)`: it is `F(G₀, G₁)` for no `G₀`, `G₁`. For
every symmetric monoidal `F₀` free on a set `G₀`, every `G₁`, `s`, `t`, every symmetric monoidal
`J : F₀ ⥤ B(ℤ/4)` and every `j`, `B(ℤ/4)` is not free on the graph (tested against targets in the
universes `(0, 0)`), by the argument of `not_isFreeSymmetricMonoidalOnGraph_bZ2`.
See more: Carqueville–Runkel, Introductory lectures on topological quantum field theory,
Definition 3.3 (p. 25).
Catalogue: qt-def-free-symmetric-monoidal-category-on-a-presentation-generator. -/
theorem not_isFreeSymmetricMonoidalOnGraph_bZ4 {G₀ : Type*} {F₀ : Type*} [Category F₀]
    [MonoidalCategory F₀] [SymmetricCategory F₀] {ι : Discrete G₀ ⥤ F₀}
    (hF₀ : IsFreeSymmetricMonoidal.{_, _, _, 0, 0} G₀ F₀ ι) {G₁ : Type*} {s t : G₁ → F₀}
    (J : F₀ ⥤ BZ4) [J.Braided] (j : ∀ f, J.obj (s f) ⟶ J.obj (t f)) :
    ¬ IsFreeSymmetricMonoidalOnGraph.{_, _, _, _, _, 0, 0} J j := fun h => by
  rcases isEmpty_or_nonempty G₁ with hG | hne
  · have := hF₀.universal BZ4
    have := h.universal BZ4
    let RF := StrongBraidedFunctor.restrict (C := BZ4) ι
    let P := StrongBraidedFunctor.precomp (C := BZ4) J
    let T := trivSBF (Multiplicative (ZMod 4)) (Multiplicative (ZMod 4))
    let α : RF.obj (P.obj (idSBF BZ4)) ⟶ RF.obj (P.obj T) :=
      Discrete.natTrans fun _ => BM.hom 1
    let R := StrongBraidedFunctor.graphRestrict (C := BZ4) (s := s) (t := t) J j
    let γ : R.obj (idSBF BZ4) ⟶ R.obj T := ⟨RF.preimage α, fun f => isEmptyElim f⟩
    exact isEmpty_hom_idSBF_trivSBF_bZ4.false (R.preimage γ)
  · obtain ⟨f₀⟩ := hne
    have := h.universal BN
    let T := trivSBF (Multiplicative (ZMod 4)) (Multiplicative ℕ)
    let P : GraphModel s t BN :=
      ⟨(StrongBraidedFunctor.precomp J).obj T, fun _ => BM.hom (Multiplicative.ofAdd 1)⟩
    let R := StrongBraidedFunctor.graphRestrict (C := BN) (s := s) (t := t) J j
    let e : R.obj (R.objPreimage P) ≅ P := R.objObjPreimageIso P
    have hc := congrArg BM.elt (e.hom.natTrans_comm f₀)
    have hi : BM.elt ((StrongBraidedFunctor.toNatTrans e.inv.nat).app (t f₀)) *
        BM.elt ((StrongBraidedFunctor.toNatTrans e.hom.nat).app (t f₀)) = 1 :=
      congrArg (fun φ : R.obj (R.objPreimage P) ⟶ R.obj (R.objPreimage P) =>
        BM.elt ((StrongBraidedFunctor.toNatTrans φ.nat).app (t f₀))) e.hom_inv_id
    have hg : BM.elt ((R.obj (R.objPreimage P)).gen f₀) = 1 :=
      elt_map_bZ4_bN (R.objPreimage P).obj.toFunctor (j f₀)
    have hP : BM.elt (P.gen f₀) = Multiplicative.ofAdd 1 := rfl
    rw [BM.elt_comp, BM.elt_comp, hg, mul_one, hP] at hc
    have h1 := congrArg Multiplicative.toAdd hc
    have h2 := congrArg Multiplicative.toAdd hi
    simp only [toAdd_mul, toAdd_ofAdd, toAdd_one] at h1 h2
    omega

end Z4

end PresentationOverNonFreeBase
