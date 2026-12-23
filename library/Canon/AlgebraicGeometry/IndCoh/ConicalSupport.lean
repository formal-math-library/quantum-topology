import Canon.AlgebraicTopology.Quasicategory.Stable
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.CategoryTheory.Elements
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.GroupTheory.GroupAction.SubMulAction

/-!
# Closed conical supports

The singular support of an ind-coherent sheaf on a quasi-smooth space `X` is a closed subset of the
space `Sing(X)` of pairs `(x, ξ)` of a point `x` of `X` and a codirection `ξ` at `x`, and with `ξ`
it contains the multiples of `ξ`.  The sheaves whose support lies in a given closed conical subset
form a stable subcategory closed under colimits.

## Main definitions

* `ComplementaryLemmas.SingularitySpaces C`: the spaces `Sing(X)` of the objects `X` of a category `C`.
* `ComplementaryLemmas.ConicalSupport 𝒞 k P`: supports of the objects of `𝒞` that are closed conical
  subsets of `P`.
-/

universe w u' v u w₁ w₂

open CategoryTheory Opposite Simplicial SSet Topology

namespace ComplementaryLemmas

/-- The spaces `Sing(X)` of singularities of the objects `X` of a category `C` of quasi-smooth
spaces, given by their points over an algebraically closed field `k`: a point of `Sing(X)` is a
point `x` of `X` with a codirection `ξ ∈ H⁻¹(T*_x X)`.  Codirections pull back along a map
`f : X ⟶ Y` from `f x` to `x`.

The points, the codirections and the topology are data.  They are not computed from a cotangent
complex of `X`, since `C` is any category and its objects need not be built from rings. -/
structure SingularitySpaces (C : Type u) [Category.{v} C] where
  /-- The ground field. -/
  k : Type u'
  [field : Field k]
  [isAlgClosed : IsAlgClosed k]
  /-- The points of `X`. -/
  points : C ⥤ Type u'
  /-- The codirections `H⁻¹(T*_x X)` at a point `x` of `X`, with their pullbacks. -/
  codirections : points.Elementsᵒᵖ ⥤ ModuleCat.{u'} k
  /-- The Zariski topology of `Sing(X)`. -/
  topology (X : C) :
    TopologicalSpace (Σ x : points.obj X, codirections.obj (op (points.elementsMk X x)))
  isClosed_zeroSection (X : C) : IsClosed[topology X] {p | p.2 = 0}
  continuous_dilation (X : C) (c : k) :
    Continuous[topology X, topology X] fun p => ⟨p.1, c • p.2⟩

namespace SingularitySpaces

variable {C : Type u} [Category.{v} C] (D : SingularitySpaces.{u'} C)

instance : Field D.k :=
  D.field

instance : IsAlgClosed D.k :=
  D.isAlgClosed

/-- The points of `Sing(X)`: a point `x` of `X` with a codirection at `x`. -/
def Sing (X : C) : Type u' :=
  Σ x : D.points.obj X, D.codirections.obj (op (D.points.elementsMk X x))

instance (X : C) : TopologicalSpace (D.Sing X) :=
  D.topology X

/-- The scalars dilate the codirections. -/
instance (X : C) : MulAction D.k (D.Sing X) where
  smul c p := ⟨p.1, c • p.2⟩
  one_smul p := Sigma.ext rfl (heq_of_eq (one_smul _ p.2))
  mul_smul c d p := Sigma.ext rfl (heq_of_eq (mul_smul c d p.2))

instance (X : C) : ContinuousConstSMul D.k (D.Sing X) :=
  ⟨D.continuous_dilation X⟩

/-- The zero section `X ⊆ Sing(X)`: the points with codirection zero. -/
def zeroSection (X : C) : SubMulAction D.k (D.Sing X) where
  carrier := {p | p.2 = 0}
  smul_mem' c _ hp := (congrArg (c • ·) hp).trans (smul_zero c)

/-- The closed conical subsets of `Sing(X)`. -/
abbrev ClosedConical (X : C) : Type u' :=
  {Λ : SubMulAction D.k (D.Sing X) // IsClosed (Λ : Set (D.Sing X))}

instance (X : C) : OrderTop (D.ClosedConical X) where
  top := ⟨⊤, isClosed_univ⟩
  le_top Λ := le_top (a := Λ.1)

variable {D}

/-- The codirections on `X` pulled back along `f : X ⟶ Y` from a conical set `Λ` of codirections on
`Y`: the image of `Λ` under the codifferential `Sing(Y) ×_Y X → Sing(X)`. -/
def pullback {X Y : C} (f : X ⟶ Y) (Λ : SubMulAction D.k (D.Sing Y)) :
    SubMulAction D.k (D.Sing X) where
  carrier := {p | ∃ q ∈ Λ, ∃ h : D.points.map f p.1 = q.1,
    D.codirections.map (CategoryOfElements.homMk (D.points.elementsMk X p.1)
      (D.points.elementsMk Y q.1) f h).op q.2 = p.2}
  smul_mem' := by
    rintro c p ⟨q, hq, h, e⟩
    exact ⟨c • q, Λ.smul_mem c hq, h, (map_smul _ c q.2).trans (congrArg (c • ·) e)⟩

theorem mem_pullback {X Y : C} {f : X ⟶ Y} {Λ : SubMulAction D.k (D.Sing Y)} {p : D.Sing X} :
    p ∈ pullback f Λ ↔ ∃ q ∈ Λ, ∃ h : D.points.map f p.1 = q.1,
      D.codirections.map (CategoryOfElements.homMk (D.points.elementsMk X p.1)
        (D.points.elementsMk Y q.1) f h).op q.2 = p.2 :=
  Iff.rfl

theorem pullback_mono {X Y : C} (f : X ⟶ Y) {Λ Λ' : SubMulAction D.k (D.Sing Y)} (h : Λ ≤ Λ') :
    pullback f Λ ≤ pullback f Λ' :=
  fun _ ⟨q, hq, e⟩ => ⟨q, h hq, e⟩

theorem pullback_id {X : C} (Λ : SubMulAction D.k (D.Sing X)) : pullback (𝟙 X) Λ = Λ := by
  have key (p : D.Sing X) (h : D.points.map (𝟙 X) p.1 = p.1) :
      D.codirections.map (CategoryOfElements.homMk (D.points.elementsMk X p.1)
        (D.points.elementsMk X p.1) (𝟙 X) h).op p.2 = p.2 :=
    congrArg (fun g => g.hom p.2) (D.codirections.map_id _)
  ext p
  refine mem_pullback.trans ⟨?_, fun hp => ⟨p, hp, by simp, key p _⟩⟩
  rintro ⟨⟨y, η⟩, hη, h, e⟩
  obtain ⟨x, ξ⟩ := p
  obtain rfl : x = y := (by simp : D.points.map (𝟙 X) x = x).symm.trans h
  obtain rfl : η = ξ := (key ⟨x, η⟩ h).symm.trans e
  exact hη

theorem pullback_comp {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) (Λ : SubMulAction D.k (D.Sing Z)) :
    pullback (f ≫ g) Λ = pullback f (pullback g Λ) := by
  have key (x : D.points.obj X) (y : D.points.obj Y) (q : D.Sing Z) (h : D.points.map f x = y)
      (h' : D.points.map g y = q.1) (h'' : D.points.map (f ≫ g) x = q.1) :
      D.codirections.map (CategoryOfElements.homMk (D.points.elementsMk X x)
        (D.points.elementsMk Z q.1) (f ≫ g) h'').op q.2 =
      D.codirections.map (CategoryOfElements.homMk (D.points.elementsMk X x)
        (D.points.elementsMk Y y) f h).op (D.codirections.map (CategoryOfElements.homMk
          (D.points.elementsMk Y y) (D.points.elementsMk Z q.1) g h').op q.2) :=
    congrArg (fun g => g.hom q.2) (D.codirections.map_comp (CategoryOfElements.homMk
      (D.points.elementsMk Y y) (D.points.elementsMk Z q.1) g h').op (CategoryOfElements.homMk
        (D.points.elementsMk X x) (D.points.elementsMk Y y) f h).op)
  ext p
  refine mem_pullback.trans ⟨?_, ?_⟩
  · rintro ⟨q, hq, h, e⟩
    have h' : D.points.map g (D.points.map f p.1) = q.1 := by simpa using h
    exact ⟨⟨D.points.map f p.1, _⟩, ⟨q, hq, h', rfl⟩, rfl, (key _ _ q rfl h' h).symm.trans e⟩
  · rintro ⟨r, ⟨q, hq, h', e'⟩, h, e⟩
    have h'' : D.points.map (f ≫ g) p.1 = q.1 := by simp [h, h']
    exact ⟨q, hq, h'', (key _ _ q h h' h'').trans ((congrArg _ e').trans e)⟩

end SingularitySpaces

/-- Supports of the objects of an ∞-category `𝒞` in a space `P` with an action of the scalars `k`.
The support of an object is closed and conical, that is, stable under all scalars, zero included.
The objects with support in a given closed conical subset form a stable subcategory closed under
small colimits, that is, they are closed under small colimits and under fibres.  The objects with
empty support are the zero objects. -/
structure ConicalSupport (𝒞 : SSet.{u}) (k : Type w₁) (P : Type w₂) [Monoid k] [MulAction k P]
    [TopologicalSpace P] where
  /-- The support of an object. -/
  supp : 𝒞 _⦋0⦌ → SubMulAction k P
  isClosed_supp (F : 𝒞 _⦋0⦌) : IsClosed (supp F : Set P)
  supp_congr {F F' : 𝒞 _⦋0⦌} : (hoObj F ≅ hoObj F') → supp F = supp F'
  supp_eq_bot_iff (F : 𝒞 _⦋0⦌) : supp F = ⊥ ↔ IsZeroVertex 𝒞 F
  supp_fibre_le (Λ : SubMulAction k P) : IsClosed (Λ : Set P) →
    ∀ ⦃F G Z H : 𝒞 _⦋0⦌⦄ ⦃a : Edge F Z⦄ ⦃b : Edge Z H⦄ ⦃i : Edge F G⦄ ⦃f : Edge G H⦄ ⦃h : Edge F H⦄
      (τ₁ : Edge.CompStruct a b h) (τ₂ : Edge.CompStruct i f h), IsZeroVertex 𝒞 Z →
        IsPullbackSquare τ₁ τ₂ → supp G ≤ Λ → supp H ≤ Λ → supp F ≤ Λ
  supp_coconeApex_le (Λ : SubMulAction k P) : IsClosed (Λ : Set P) →
    ∀ (K : SSet.{u}) (_ : ∀ n, Small.{w} (K.obj n)) (p : K ⟶ 𝒞) (c : (coconeSpace p) _⦋0⦌),
      IsColimitCocone c → (∀ v : K _⦋0⦌, supp (p.app _ v) ≤ Λ) → supp (coconeApex c) ≤ Λ

end ComplementaryLemmas
