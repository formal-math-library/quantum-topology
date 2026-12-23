import Canon.AlgebraicTopology.TQFT.ModularFunctor.BasicData
import Canon.Topology.ThreeManifold.ReshetikhinTuraev.FramingConstants

open CategoryTheory MonoidalCategory ExtendedSurface ModularFunctor.LabelSet

universe v u

namespace CategoryTheory.RibbonCategory

variable (C : Type u) [Category.{v} C] [MonoidalCategory C]

/-- `V₁ = (1)_1 = Hom(𝟙, 𝟙)`: the basic datum of the disk labelled by the trivial label, the
invariants of the trivial representation `1`, canonically `ℂ` when `𝟙` is absolutely simple.
See more: Walker, On Witten's 3-manifold invariants (1991), p. 88, prose.
Catalogue: qt-def-basic-datum-v1. -/
abbrev unitSpace : Type v := 𝟙_ C ⟶ 𝟙_ C

variable {C}

/-- `V_{a,â} = (a ⊗ â)_1 = Hom(𝟙, a ⊗ aᘁ)`: the basic datum of the annulus labelled `a`, `â`, the
trivial-isotypic part of `a ⊗ â`, with `â` the right dual `aᘁ` (so `V_{a,â} ≅ End a`).
See more: Walker, On Witten's 3-manifold invariants (1991), p. 88, prose.
Catalogue: qt-def-basic-datum-va. -/
abbrev dualPairSpace (a : C) [HasRightDual a] : Type v := 𝟙_ C ⟶ a ⊗ aᘁ

variable [BraidedCategory C] [BalancedCategory C]

/-- The rotation `Hom(𝟙, x ⊗ y) → Hom(𝟙, y ⊗ x)`, which turns the second factor round to the front:
the braiding `c_{x,y}`, the twist of `y` undoing the turn of its framing.
See more: Walker, On Witten's 3-manifold invariants (1991), p. 88-89, prose.
Catalogue: qt-con-action-of-the-mapping-class-groupoids-m-p-m-a-m-d-on-the-bas. -/
def rotateInvariant {x y : C} (v : 𝟙_ C ⟶ x ⊗ y) : 𝟙_ C ⟶ y ⊗ x :=
  v ≫ (β_ x y).hom ≫ (BalancedCategory.twist y).hom ▷ x

end CategoryTheory.RibbonCategory

namespace CategoryTheory.MonoidalCategory

variable (C : Type u) [Category.{v} C] [MonoidalCategory C]

/-- `x₀ ⊗ (x₁ ⊗ (⋯ ⊗ x_{n-1}))` (`𝟙` for `n = 0`, `x₀` for `n = 1`), so that
`Hom(𝟙, tensorFin 3 ![a, b, c]) = (a ⊗ b ⊗ c)_1 = V_abc` and `Hom(𝟙, tensorFin 1 ![1]) = V₁`.
See more: Walker, On Witten's 3-manifold invariants (1991), p. 88-89, prose.
Catalogue: qt-con-action-of-the-mapping-class-groupoids-m-p-m-a-m-d-on-the-bas. -/
def tensorFin : (n : ℕ) → (Fin n → C) → C
  | 0, _ => 𝟙_ C
  | 1, x => x 0
  | n + 2, x => x 0 ⊗ tensorFin (n + 1) (Fin.tail x)

end CategoryTheory.MonoidalCategory

namespace ModularFunctor

open CategoryTheory.RibbonCategory

variable (L : Type) [ModularFunctor.LabelSet L] (C : Type u) [Category.{v} C]
  [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C] [RibbonCategory C]
  [Preadditive C] [Linear ℂ C]

/-- An action of the mapping class groupoid `M(Q_n)` on the invariant spaces
`Hom(𝟙, l₀ ⊗ ⋯ ⊗ l_{n-1})` of labelings `l` realised by `obj`: linear isomorphisms `f_*` for the
le-morphisms `Q_l → Q_{l'}`, functorial, in which the Dehn twist about the circle `j` acts by the
twist `θ` of the object `l_j` and the central element `C = (id, 1)` by the number `c₊`.
See more: Walker, On Witten's 3-manifold invariants (1991), p. 88-89, prose.
Catalogue: qt-con-action-of-the-mapping-class-groupoids-m-p-m-a-m-d-on-the-bas. -/
structure InvariantAction {n : ℕ} (Q : StandardSurface n) (obj : L → C) (cPlus : ℂ) where
  /-- The action `f_*`. -/
  map : ∀ {l l' : Fin n → L}, (Q.labeled l).Hom (Q.labeled l') →
    (𝟙_ C ⟶ tensorFin C n (obj ∘ l)) ≃ₗ[ℂ] (𝟙_ C ⟶ tensorFin C n (obj ∘ l'))
  map_id : ∀ {l} (f : (Q.labeled l).Hom (Q.labeled l)),
    f.toExtendedMorphism = ExtendedMorphism.id _ → map f = LinearEquiv.refl ℂ _
  map_comp : ∀ {l₁ l₂ l₃ : Fin n → L} (f : (Q.labeled l₁).Hom (Q.labeled l₂))
    (g : (Q.labeled l₂).Hom (Q.labeled l₃)) (h : (Q.labeled l₁).Hom (Q.labeled l₃)),
    h.toExtendedMorphism = g.toExtendedMorphism.comp f.toExtendedMorphism →
      map h = (map f).trans (map g)
  /-- The Dehn twist about the circle `j` acts by the twist of the object `l_j`. -/
  map_twist : ∀ (j : Fin n) {l} (f : (Q.labeled l).Hom (Q.labeled l)),
    f.toExtendedMorphism.framing = 0 → Q.IsTwist j f.toExtendedMorphism.mappingClass →
      ∀ v, map f v = twistScalar (obj (l j)) • v
  /-- The central element `C = (id, 1)` acts by `C₊`. -/
  map_central : ∀ {l} (f : (Q.labeled l).Hom (Q.labeled l)),
    f.toExtendedMorphism = Q.toExtendedSurface.framingShift → ∀ v, map f v = cPlus • v

variable [IsAbsolutelySimple ℂ (𝟙_ C)]

/-- The actions of `M(P)`, `M(A)`, `M(D)` on the basic data `V_abc`, `V_{a,â}`, `V₁` of a modular
Hopf algebra, for its category `C` of representations: the labels are the simple objects, the Dehn
twists act by the twists of these objects, the rotations of `P` and `A` by turning the last factor
round to the front, the half twist of `P` by the inverse braiding of the last two factors, and the
central element `C` by `C₊` on all three.
See more: Walker, On Witten's 3-manifold invariants (1991), p. 88-89, prose.
Catalogue: qt-con-action-of-the-mapping-class-groupoids-m-p-m-a-m-d-on-the-bas. -/
structure BasicDatumAction (P : StandardSurface 3) (A : StandardSurface 2)
    (D : StandardSurface 1) where
  /-- The object realising each label. -/
  obj : L → C
  isAbsolutelySimple : ∀ a, IsAbsolutelySimple ℂ (obj a)
  /-- Each simple object is realised by exactly one label. -/
  existsUnique_iso : ∀ X : C, Simple X → ∃! a, Nonempty (X ≅ obj a)
  /-- The trivial label is the unit: `V₁ = Hom(𝟙, obj 1) ≅ Hom(𝟙, 𝟙)`. -/
  unitIso : obj one ≅ 𝟙_ C
  /-- `â ≅ a*`: `V_{a,â} = Hom(𝟙, obj a ⊗ obj â) ≅ Hom(𝟙, obj a ⊗ (obj a)ᘁ)`. -/
  dualIso : ∀ a, obj (dual a) ≅ (obj a)ᘁ
  /-- The chosen root `X` of `Σ_a (dim_q a)²`, which enters `C₊`. -/
  root : {X : ℂ // X ^ 2 = globalDim C}
  /-- `M(P)` acting on `V_abc`. -/
  pants : InvariantAction L C P obj (framingConstantPlus root)
  /-- `M(A)` acting on `V_{a,b}`. -/
  annulus : InvariantAction L C A obj (framingConstantPlus root)
  /-- `M(D)` acting on `V_a`. -/
  disk : InvariantAction L C D obj (framingConstantPlus root)
  /-- The rotation of `P` acts by the rotation of the three factors. -/
  pants_rotation : ∀ {a b c : L} (f : (P.labeled ![a, b, c]).Hom (P.labeled ![c, a, b])),
    f.toExtendedMorphism.framing = 0 →
    (∃ σ : P.Seams, σ.IsRotation f.toExtendedMorphism.mappingClass) →
    ∀ v : 𝟙_ C ⟶ obj a ⊗ obj b ⊗ obj c, pants.map f v = rotateInvariant (v ≫ (α_ _ _ _).inv)
  /-- The half twist of `P` acts by the inverse braiding of the last two factors. -/
  pants_halfTwist : ∀ {a b c : L} (f : (P.labeled ![a, b, c]).Hom (P.labeled ![a, c, b])),
    f.toExtendedMorphism.framing = 0 → P.IsHalfTwist f.toExtendedMorphism.mappingClass →
    ∀ v : 𝟙_ C ⟶ obj a ⊗ obj b ⊗ obj c,
      pants.map f v = v ≫ obj a ◁ (β_ (obj c) (obj b)).inv
  /-- The rotation of `A` acts by the rotation of the two factors. -/
  annulus_rotation : ∀ {a b : L} (f : (A.labeled ![a, b]).Hom (A.labeled ![b, a])),
    f.toExtendedMorphism.framing = 0 →
    (∃ σ : A.Seams, σ.IsRotation f.toExtendedMorphism.mappingClass) →
    ∀ v : 𝟙_ C ⟶ obj a ⊗ obj b, annulus.map f v = rotateInvariant v

end ModularFunctor
