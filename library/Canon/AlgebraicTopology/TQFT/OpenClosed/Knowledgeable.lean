import Canon.Geometry.Manifold.Bordism.OpenClosed.Generators
import Canon.CategoryTheory.Monoidal.Functor.Strong
import Canon.CategoryTheory.Monoidal.Frobenius.Knowledgeable

noncomputable section
universe u v w w'

open Set Topology Manifold Function CategoryTheory MonoidalCategory MonObj ComonObj
open scoped ContDiff
local notation "𝓠" m:max => modelWithCornersEuclideanQuadrant m

variable {S : Type v}

/-- `x ⊔ y`: the sequences `n⃗` and both colourings `γ±` concatenated, `x` first.
See more: Lauda–Pfeiffer, Open-closed strings, §5, implicit (in the formula of Definition 5.5).
Catalogue: qt-con-s-coloured-open-closed-cobordism-category. -/
def OpenClosedObject.append (x y : OpenClosedObject S) : OpenClosedObject S where
  length := x.length + y.length
  seq := Fin.append x.seq y.seq
  colourPlus := Fin.append x.colourPlus y.colourPlus
  colourMinus := Fin.append x.colourMinus y.colourMinus
  isSome_colourPlus j := Fin.addCases (fun i => by simp [x.isSome_colourPlus])
    (fun i => by simp [y.isSome_colourPlus]) j
  isSome_colourMinus j := Fin.addCases (fun i => by simp [x.isSome_colourMinus])
    (fun i => by simp [y.isSome_colourMinus]) j

/-- The block swap: piece `j` of `x` to `|y| + j`, piece `|x| + i` to `i`; `σ : x ⊔ y → y ⊔ x`.
See more: Lauda–Pfeiffer, Open-closed strings, §5, implicit (in the formula of Definition 5.5).
Catalogue: qt-con-s-coloured-open-closed-cobordism-category. -/
def OpenClosedObject.swapPerm (x y : OpenClosedObject S) : Equiv.Perm (Fin (x.length + y.length)) :=
  finAddFlip.trans (finCongr (Nat.add_comm _ _))

/-- The translation that makes room for `b` further pieces after the first `a` ones: the points
to the right of `a + 1/2` move `b` units to the right. -/
def targetShift (a b : ℕ) (p : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  if p 0 < a + 1 / 2 then p else p + !₂[(b : ℝ), 0]

/-- `h = f ⊔ g`: a representative of `h : x ⊔ x' → y ⊔ y'` is the disjoint union of ones of `f`,
`g`, charts and colourings restricted.
See more: Lauda–Pfeiffer, Open-closed strings, §5, implicit (in the formula of Definition 5.5).
Catalogue: qt-con-s-coloured-open-closed-cobordism-category. -/
def OpenClosedObject.Hom.IsColouredFreeUnion {x y x' y' x'' y'' : OpenClosedObject S}
    (h : Hom.{u} x'' y'') (f : Hom.{u} x y) (g : Hom.{u} x' y') : Prop :=
  x'' = x.append x' ∧ y'' = y.append y' ∧
  ∃ (T : HomRep.{u} x'' y'') (P : HomRep.{u} x y) (Q : HomRep.{u} x' y')
    (j : P.cob.carrier → T.cob.carrier) (j' : Q.cob.carrier → T.cob.carrier),
    Quot.mk _ T = h ∧ Quot.mk _ P = f ∧ Quot.mk _ Q = g ∧
    ContMDiff (𝓠 2) (𝓠 2) ∞ j ∧ IsOpenEmbedding j ∧ (∀ p, Injective (mfderiv (𝓠 2) (𝓠 2) j p)) ∧
    ContMDiff (𝓠 2) (𝓠 2) ∞ j' ∧ IsOpenEmbedding j' ∧
      (∀ p, Injective (mfderiv (𝓠 2) (𝓠 2) j' p)) ∧
    P.cob.orientation.IsPreservedBy T.cob.orientation j ∧
    Q.cob.orientation.IsPreservedBy T.cob.orientation j' ∧ IsCompl (range j) (range j') ∧
    T.cob.faces.face 1 = j '' P.cob.faces.face 1 ∪ j' '' Q.cob.faces.face 1 ∧
    (∀ p hp hq, T.cob.colouring (.mk ⟨j p, hq⟩) = P.cob.colouring (.mk ⟨p, hp⟩)) ∧
    (∀ p hp hq, T.cob.colouring (.mk ⟨j' p, hq⟩) = Q.cob.colouring (.mk ⟨p, hp⟩)) ∧
    (∀ p hp hq, T.chart ⟨targetShift x.length x'.length p, hq⟩ = j (P.chart ⟨p, hp⟩)) ∧
    ∀ p hp hq, T.chart ⟨!₂[(x.length : ℝ), 0] + targetShift x'.length y.length p, hq⟩ =
      j' (Q.chart ⟨p, hp⟩)

namespace OpenClosedCobordismCategory
open OpenClosedObject
variable (C : OpenClosedCobordismCategory.{u, v} S)

/-- An object of the category `2Cob^ext(S)` whose composition and identities are those of `C`. -/
@[ext]
structure Carrier (_C : OpenClosedCobordismCategory.{u, v} S) : Type v where
  /-- the finite sequence of circles and coloured intervals -/
  obj : OpenClosedObject S

instance : Category.{max (u + 1) v} C.Carrier where
  Hom x y := OpenClosedObject.Hom.{u, v} x.obj y.obj
  id x := C.id x.obj
  comp f g := C.comp f g
  id_comp f := C.id_comp f
  comp_id f := C.comp_id f
  assoc f g h := C.assoc f g h

/-- The symmetric monoidal structure on `C.Carrier` is that of `2Cob^ext(S)`: `x ⊗ y = x ⊔ y`,
`𝟙_ = ∅`,
`f ⊗ g` the free union, `α`, `λ`, `ρ` identity cylinders, `β_{x,y} = σ_{x ⊔ y}`.
See more: Lauda–Pfeiffer, Open-closed strings, §5, implicit (in the formula of Definition 5.5).
Catalogue: qt-con-s-coloured-open-closed-cobordism-category. -/
class IsDisjointUnionMonoidal [MonoidalCategory C.Carrier]
    [SymmetricCategory C.Carrier] : Prop where
  tensorObj_eq (x y : C.Carrier) : (x ⊗ y).obj = append x.obj y.obj
  tensorUnit_length : (𝟙_ C.Carrier).obj.length = 0
  tensorHom_isFreeUnion {x y x' y' : C.Carrier} (f : x ⟶ y) (g : x' ⟶ y') :
    Hom.IsColouredFreeUnion (x'' := (x ⊗ x').obj) (y'' := (y ⊗ y').obj) (f ⊗ₘ g) f g
  associator_heq (x y z : C.Carrier) : HEq (α_ x y z).hom (𝟙 ((x ⊗ y) ⊗ z))
  leftUnitor_heq (x : C.Carrier) : HEq (λ_ x).hom (𝟙 (𝟙_ C.Carrier ⊗ x))
  rightUnitor_heq (x : C.Carrier) : HEq (ρ_ x).hom (𝟙 (x ⊗ 𝟙_ C.Carrier))
  braiding_heq (x y : C.Carrier) : HEq (β_ x y).hom
    (C.symm (append x.obj y.obj) (swapPerm x.obj y.obj))

variable [MonoidalCategory C.Carrier] [SymmetricCategory C.Carrier]
  (𝒞 : Type w) [Category.{w'} 𝒞] [MonoidalCategory 𝒞] [SymmetricCategory 𝒞]

/-- `OC-TQFT^(S)(𝒞) = Symm-Mon(2Cob^ext(S), 𝒞)`; morphisms are monoidal natural transformations.
See more: Lauda–Pfeiffer, Open-closed strings, Definition 5.5.
Catalogue: qt-def-open-closed-tqfts-with-boundary-labels. -/
abbrev ColouredOpenClosedTQFT [C.IsDisjointUnionMonoidal] : Type _ := BraidedFunctor C.Carrier 𝒞

end OpenClosedCobordismCategory

open OpenClosedCobordismCategory
variable (C : OpenClosedCobordismCategory.{u, 0} Unit) [MonoidalCategory C.Carrier]
  [SymmetricCategory C.Carrier] (𝒞 : Type w) [Category.{w'} 𝒞] [MonoidalCategory 𝒞]
  [SymmetricCategory 𝒞]

/-- `OC-TQFT(𝒞) = Symm-Mon(2Cob^ext, 𝒞)`, `2Cob^ext = 2Cob^ext({∗})`; morphisms are monoidal.
See more: Lauda–Pfeiffer, Open-closed strings, Definition 4.1.
Catalogue: qt-def-open-closed-topological-quantum-field-theory. -/
abbrev OpenClosedCobordismCategory.UncolouredTQFT [C.IsDisjointUnionMonoidal] : Type _ :=
  ColouredOpenClosedTQFT C 𝒞

namespace CategoryTheory.KnowledgeableFrobenius
variable {𝒞} (K : KnowledgeableFrobenius 𝒞)

/-- `Ξ(n⃗) = ((Ξ(n₁) ⊗ Ξ(n₂)) ⊗ ⋯) ⊗ Ξ(n_k)`, bracketed left, `Ξ(0) = C`, `Ξ(1) = A`, `Ξ(∅) = 𝟙`.
See more: Lauda–Pfeiffer, Open-closed strings, p. 40, proof of Theorem 4.2.
Catalogue: qt-con-the-functor-realizing-the-equivalence-2cobext-th-k-frob. -/
def word : List (Fin 2) → 𝒞
  | [] => 𝟙_ 𝒞
  | n :: l => l.foldl (fun X m => X ⊗ ![K.C, K.A] m) (![K.C, K.A] n)

/-- `Ξ` on the generators: `μ`, `Δ`, `η`, `ε` of `C` and of `A`, and `ı`, `ı*`.
See more: Lauda–Pfeiffer, Open-closed strings, p. 40, proof of Theorem 4.2.
Catalogue: qt-con-the-functor-realizing-the-equivalence-2cobext-th-k-frob. -/
def generatorMap : ∀ g : OpenClosedGenerator, K.word g.sourceSeq ⟶ K.word g.targetSeq
  | .mulClosed => μ[K.C] | .comulClosed => Δ[K.C] | .unitClosed => η[K.C]
  | .counitClosed => ε[K.C] | .mulOpen => μ[K.A] | .comulOpen => Δ[K.A] | .unitOpen => η[K.A]
  | .counitOpen => ε[K.A] | .zipper => K.ι | .cozipper => K.ιStar

end CategoryTheory.KnowledgeableFrobenius

/-- The circle `(0)` of `2Cob^ext`. -/
abbrev OpenClosedCobordismCategory.circle : C.Carrier :=
  ⟨OpenClosedObject.ofSeq [(0 : Fin 2)].get⟩

/-- The interval `(1)` of `2Cob^ext`. -/
abbrev OpenClosedCobordismCategory.interval : C.Carrier :=
  ⟨OpenClosedObject.ofSeq [(1 : Fin 2)].get⟩

open OpenClosedObject OpenClosedGenerator in
variable {𝒞} in
/-- `Z` is `Ξ` for `K`: `Z(0) = C`, `Z(1) = A`, and each generator, read through the comparison maps
`μ`, `δ`, `ε`, `η` of `Z` (`f₀` a realisation, `f` the same cobordism between the `⊗`-words), goes
to its structure map of `K`. `Z(n⃗) ≅ Ξ(n⃗)` follows through `μ` and associators; neither `𝒞` nor
`Z` is strict. At `(𝒞, K) = Th(K-Frob)` (`IsFreeSymmetricMonoidalOnKnowledgeableFrobenius`) it is
`Ξ : 2Cob^ext ⥤ Th`.
See more: Lauda–Pfeiffer, Open-closed strings, p. 40, proof of Theorem 4.2.
Catalogue: qt-con-the-functor-realizing-the-equivalence-2cobext-th-k-frob. -/
structure OpenClosedCobordismCategory.IsGeneratedBy [C.IsDisjointUnionMonoidal] (Z : C.Carrier ⥤ 𝒞)
    [Z.Braided] (K : KnowledgeableFrobenius 𝒞) : Prop where
  /-- `Ξ(0) = C` -/
  obj_circle : Z.obj C.circle = K.C
  /-- `Ξ(1) = A` -/
  obj_interval : Z.obj C.interval = K.A
  /-- the closed multiplication goes to `μ[C]` -/
  map_mulClosed (f : C.circle ⊗ C.circle ⟶ C.circle) (f₀ : Hom.{u} _ _) :
      HEq f f₀ → mulClosed.IsRealisedBy f₀ →
    HEq (Functor.LaxMonoidal.μ Z C.circle C.circle ≫ Z.map f) (K.generatorMap mulClosed)
  /-- the closed comultiplication goes to `Δ[C]` -/
  map_comulClosed (f : C.circle ⟶ C.circle ⊗ C.circle) (f₀ : Hom.{u} _ _) :
      HEq f f₀ → comulClosed.IsRealisedBy f₀ →
    HEq (Z.map f ≫ Functor.OplaxMonoidal.δ Z C.circle C.circle) (K.generatorMap comulClosed)
  /-- the closed unit goes to `η[C]` -/
  map_unitClosed (f : 𝟙_ C.Carrier ⟶ C.circle) (f₀ : Hom.{u} _ _) :
      HEq f f₀ → unitClosed.IsRealisedBy f₀ →
    HEq (Functor.LaxMonoidal.ε Z ≫ Z.map f) (K.generatorMap unitClosed)
  /-- the closed counit goes to `ε[C]` -/
  map_counitClosed (f : C.circle ⟶ 𝟙_ C.Carrier) (f₀ : Hom.{u} _ _) :
      HEq f f₀ →
    counitClosed.IsRealisedBy f₀ →
      HEq (Z.map f ≫ Functor.OplaxMonoidal.η Z) (K.generatorMap counitClosed)
  /-- the open multiplication goes to `μ[A]` -/
  map_mulOpen (f : C.interval ⊗ C.interval ⟶ C.interval) (f₀ : Hom.{u} _ _) :
      HEq f f₀ → mulOpen.IsRealisedBy f₀ →
    HEq (Functor.LaxMonoidal.μ Z C.interval C.interval ≫ Z.map f) (K.generatorMap mulOpen)
  /-- the open comultiplication goes to `Δ[A]` -/
  map_comulOpen (f : C.interval ⟶ C.interval ⊗ C.interval) (f₀ : Hom.{u} _ _) :
      HEq f f₀ → comulOpen.IsRealisedBy f₀ →
    HEq (Z.map f ≫ Functor.OplaxMonoidal.δ Z C.interval C.interval) (K.generatorMap comulOpen)
  /-- the open unit goes to `η[A]` -/
  map_unitOpen (f : 𝟙_ C.Carrier ⟶ C.interval) (f₀ : Hom.{u} _ _) :
      HEq f f₀ → unitOpen.IsRealisedBy f₀ →
    HEq (Functor.LaxMonoidal.ε Z ≫ Z.map f) (K.generatorMap unitOpen)
  /-- the open counit goes to `ε[A]` -/
  map_counitOpen (f : C.interval ⟶ 𝟙_ C.Carrier) (f₀ : Hom.{u} _ _) :
      HEq f f₀ → counitOpen.IsRealisedBy f₀ →
    HEq (Z.map f ≫ Functor.OplaxMonoidal.η Z) (K.generatorMap counitOpen)
  /-- the zipper goes to `ı` -/
  map_zipper (f : C.circle ⟶ C.interval) (f₀ : Hom.{u} _ _) :
      HEq f f₀ → zipper.IsRealisedBy f₀ →
    HEq (Z.map f) (K.generatorMap zipper)
  /-- the cozipper goes to `ı*` -/
  map_cozipper (f : C.interval ⟶ C.circle) (f₀ : Hom.{u} _ _) :
      HEq f f₀ → cozipper.IsRealisedBy f₀ →
    HEq (Z.map f) (K.generatorMap cozipper)
