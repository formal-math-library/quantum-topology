import Canon.DerivedGeometry.AnimatedModule
import Canon.DerivedGeometry.Derivation.AlgebraMaps
import Canon.InfinityCat.CoCartesian
import Canon.InfinityCat.StronglyInitial

/-!
# Derivations and cotangent complexes of animated algebras

For a map `f : A ⟶ B` of animated algebras and a connective `B`-module `M`, an `A`-derivation of
`B` into `M` is a map of `A`-algebras over `B` from `B` to the trivial square-zero extension
`B ⊕ M`.  Such a map is a diagram of algebras of the shape of the partially ordered set with two
chains `a ≤ b₀ ≤ e ≤ b'` and `a ≤ b ≤ e ≤ b'`, the second chain giving `B ⊕ M` its structure of
an `A`-algebra over `B` and the first giving the derivation.  A cotangent complex of `f` is an
initial derivation.

## Main definitions

* `DerivedGeometry.derivations k`: the infinity-category of maps of animated algebras with a
  module and a derivation into it.
* `DerivedGeometry.IsCotangentComplex f d`: the derivation `d` of `f` is universal.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Simplicial Opposite

namespace DerivedGeometry

/-- The vertices of the shape of a derivation: the algebra `a` at the base, the two copies `b₀`
and `b` of the algebra over it, the square-zero extension `e` and the algebra `b'` below it. -/
inductive DerivationShape
  | base
  | overBase (isDomain : Bool)
  | extension
  | target
  deriving DecidableEq

namespace DerivationShape

/-- The height of a vertex of the shape. -/
def height (x : DerivationShape) : ℕ :=
  match x with
  | .base => 0
  | .overBase _ => 1
  | .extension => 2
  | .target => 3

instance : LE DerivationShape :=
  ⟨fun x y => x = y ∨ x.height < y.height⟩

instance (x y : DerivationShape) : Decidable (x ≤ y) :=
  inferInstanceAs (Decidable (x = y ∨ x.height < y.height))

instance : PartialOrder DerivationShape where
  le_refl x := Or.inl rfl
  le_trans x y z h h' := by
    rcases h with rfl | h
    · exact h'
    · rcases h' with rfl | h'
      · exact Or.inr h
      · exact Or.inr (h.trans h')
  le_antisymm x y h h' := by
    rcases h with rfl | h
    · rfl
    · rcases h' with rfl | h'
      · rfl
      · exact absurd (h.trans h') (lt_irrefl _)

/-- The triangle on three vertices in ascending order. -/
def triangle (v : Fin 3 → DerivationShape) (hv : Monotone v) :
    (Δ[2] : SSet.{u}) ⟶ nerve (ULift.{u} DerivationShape) :=
  (SSet.stdSimplex.isoNerve.{u} 2).hom ≫
    nerveMap ((Monotone.functor (f := fun i : ULift.{u} (Fin 3) => ULift.up (v i.down))
      (fun _ _ h => hv h)))

/-- The triangle `a ≤ b₀ ≤ b'`. -/
def sourceTriangle : (Δ[2] : SSet.{u}) ⟶ nerve (ULift.{u} DerivationShape) :=
  triangle ![base, overBase true, target] (Fin.monotone_iff_le_succ.2 (by decide))

/-- The triangle `a ≤ b ≤ b'`. -/
def algebraTriangle : (Δ[2] : SSet.{u}) ⟶ nerve (ULift.{u} DerivationShape) :=
  triangle ![base, overBase false, target] (Fin.monotone_iff_le_succ.2 (by decide))

/-- The triangle `b ≤ e ≤ b'`. -/
def extensionTriangle : (Δ[2] : SSet.{u}) ⟶ nerve (ULift.{u} DerivationShape) :=
  triangle ![overBase false, extension, target] (Fin.monotone_iff_le_succ.2 (by decide))

end DerivationShape

variable (k : Type u) [CommRing k]

/-- The infinity-category of all functors to spaces on the opposite of the category of polynomial
algebras, in which animated algebras form a full subcategory. -/
noncomputable abbrev algebraPresheaves : SSet.{u + 1} :=
  (ihom (opIndex (PolynomialAlgebraCat k))).obj SSet.infinityCategoryOfSpaces.{u}

open PolynomialModuleCat in
/-- The chain of functors `R ↦ (R, 0)`, `R ↦ (R, Ω_R)`, `R ↦ (R, 0)` on the opposite of the
category of polynomial algebras. -/
noncomputable def squareZeroChain :
    ComposableArrows (AsSmall.{u + 1} (PolynomialAlgebraCat k)ᵒᵖ ⥤
      AsSmall.{u + 1} (PolynomialModuleCat k)ᵒᵖ) 2 :=
  ComposableArrows.mk₂
    (Functor.whiskerLeft AsSmall.down
      (Functor.whiskerRight (NatTrans.op (ofDifferentials k)) AsSmall.up))
    (Functor.whiskerLeft AsSmall.down
      (Functor.whiskerRight (NatTrans.op (toDifferentials k)) AsSmall.up))

/-- The homotopy between restriction functors that the chain gives. -/
noncomputable def squareZeroHomotopy :
    opIndex (PolynomialAlgebraCat k) ⊗ (Δ[2] : SSet.{u + 1}) ⟶ opIndex (PolynomialModuleCat k) where
  app d := ↾fun x =>
    let y : ComposableArrows (AsSmall.{u + 1} (PolynomialAlgebraCat k)ᵒᵖ) d.unop.len := x.1
    let i : Fin (d.unop.len + 1) →o Fin 3 := SSet.stdSimplex.asOrderHom x.2
    ((i.monotone.functor ⋙ squareZeroChain k).prod' y) ⋙ Functor.uncurry.obj (𝟭 _)
  naturality _ _ _ := rfl

/-- The triangle `B ⟶ B ⊕ M ⟶ B` of a pair `(B, M)`: the zero section followed by the projection,
whose composite is the identity.

See more: lurie-sag, Construction 25.3.1.6 -/
noncomputable def squareZeroTriangle : animatedModules k ⟶ (ihom (Δ[2] : SSet.{u + 1})).obj
    (algebraPresheaves k) :=
  curry (curry ((α_ _ _ _).inv ≫ (squareZeroHomotopy k ▷ _) ≫
    (opIndex (PolynomialModuleCat k) ◁ animatedModules.ι k) ≫
      (ihom.ev (opIndex (PolynomialModuleCat k))).app SSet.infinityCategoryOfSpaces.{u}))

/-- The map from the square to the triangle with given values at the vertices. -/
noncomputable def squareToTriangle (g : Fin 2 → Fin 2 → Fin 3)
    (hg : Monotone fun x : Fin 2 × Fin 2 => g x.1 x.2) :
    (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ Δ[2] where
  app d := ↾fun x => SSet.stdSimplex.objEquiv.symm (SimplexCategory.mkHom
    ⟨fun i => g (SSet.stdSimplex.asOrderHom x.1 i) (SSet.stdSimplex.asOrderHom x.2 i),
      fun _ _ h => hg (a := (_, _)) (b := (_, _)) ⟨(SSet.stdSimplex.asOrderHom x.1).monotone h,
        (SSet.stdSimplex.asOrderHom x.2).monotone h⟩⟩)
  naturality _ _ _ := rfl

variable {k}

/-- For a triangle `A ⟶ B ⟶ C` of animated algebras, the square from `A ⟶ B` to `A ⟶ C` that is
the identity on `A`, as an edge of maps of animated algebras.

See more: standard textbooks -/
noncomputable def firstSquare (σ : (animatedAlgebras k) _⦋2⦌) : (animatedAlgebraMaps k) _⦋1⦌ :=
  SSet.yonedaEquiv (curry (squareToTriangle ![![0, 0], ![1, 2]]
    (by intro x y h; revert h; revert x y; decide) ≫ SSet.yonedaEquiv.symm σ))

/-- For a triangle `A ⟶ B ⟶ C` of animated algebras, the square from `A ⟶ C` to `B ⟶ C` that is
the identity on `C`, as an edge of maps of animated algebras.

See more: standard textbooks -/
noncomputable def secondSquare (σ : (animatedAlgebras k) _⦋2⦌) : (animatedAlgebraMaps k) _⦋1⦌ :=
  SSet.yonedaEquiv (curry (squareToTriangle ![![0, 1], ![2, 2]]
    (by intro x y h; revert h; revert x y; decide) ≫ SSet.yonedaEquiv.symm σ))

variable (k)

/-- The ambient simplicial set of a map of algebras, a pair and a diagram of the shape of a
derivation.

See more: standard textbooks -/
noncomputable abbrev derivationData : SSet.{u + 1} :=
  animatedAlgebraMaps k ⊗ (animatedModules k ⊗
    (ihom (nerve (ULift.{u + 1} DerivationShape))).obj (algebraPresheaves k))

/-- The map of a derivation, as a map of functors to spaces. -/
noncomputable def derivationData.map :
    derivationData k ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj (algebraPresheaves k) :=
  fst _ _ ≫ (ihom Δ[1]).map (animatedAlgebras.ι k)

/-- The pair of a derivation. -/
noncomputable def derivationData.pair : derivationData k ⟶ animatedModules k :=
  snd _ _ ≫ fst _ _

/-- The diagram of a derivation. -/
noncomputable def derivationData.diagram : derivationData k ⟶
    (ihom (nerve (ULift.{u + 1} DerivationShape))).obj (algebraPresheaves k) :=
  snd _ _ ≫ snd _ _

/-- The simplices on which two maps of simplicial sets agree. -/
def equalizerSubcomplex {X Y : SSet.{u}} (f g : X ⟶ Y) : X.Subcomplex where
  obj n := {x | f.app n x = g.app n x}
  map {n m} φ x hx := by
    change f.app m (X.map φ x) = g.app m (X.map φ x)
    rw [NatTrans.naturality_apply, NatTrans.naturality_apply]
    exact congrArg _ hx

open DerivationShape in
/-- The infinity-category of derivations.  An object is a map `f : A ⟶ B` of animated algebras, a
connective `B`-module `M` and a map `B ⟶ B ⊕ M` of `A`-algebras over `B`: a diagram of algebras on
the two chains `a ≤ b₀ ≤ e ≤ b'` and `a ≤ b ≤ e ≤ b'` whose triangles at `a, b₀, b'` and at
`a, b, b'` are the degenerate triangle of `f` and whose triangle at `b, e, b'` is
`B ⟶ B ⊕ M ⟶ B`.

See more: lurie-sag, Definition 25.3.1.4 ; lurie-ha, Definition 7.3.2.14
Convention: a map of A-algebras over B is the coherent diagram described; the algebra of M is required to be the target B of f on the nose, through the projection of pairs to algebras. -/
noncomputable def derivations : (derivationData k).Subcomplex :=
  equalizerSubcomplex
      (derivationData.pair k ≫ animatedModules.toAlgebra k ≫ animatedAlgebras.ι k)
      (derivationData.map k ≫
        lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1)) (𝟙 _) ≫
          (ihom.ev _).app (algebraPresheaves k)) ⊓
    (equalizerSubcomplex
      (derivationData.diagram k ≫ (pre sourceTriangle).app _)
      (derivationData.map k ≫ (pre (SSet.stdSimplex.σ 1)).app _) ⊓
    (equalizerSubcomplex
      (derivationData.diagram k ≫ (pre algebraTriangle).app _)
      (derivationData.map k ≫ (pre (SSet.stdSimplex.σ 1)).app _) ⊓
    equalizerSubcomplex
      (derivationData.diagram k ≫ (pre extensionTriangle).app _)
      (derivationData.pair k ≫ squareZeroTriangle k)))

/-- The map of algebras of a derivation.

See more: lurie-sag, Definition 25.3.1.4 -/
noncomputable def derivations.toMap :
    (derivations k : SSet.{u + 1}) ⟶ animatedAlgebraMaps k :=
  (derivations k).ι ≫ fst _ _

/-- The pair of an algebra and a module of a derivation.

See more: lurie-sag, Definition 25.3.1.4 -/
noncomputable def derivations.toPair :
    (derivations k : SSet.{u + 1}) ⟶ animatedModules k :=
  (derivations k).ι ≫ derivationData.pair k

variable {k}

/-- The infinity-category of derivations of a map `f : A ⟶ B` of animated algebras: the fibre over
`f` of the derivations, whose objects are connective `B`-modules `M` with maps of `A`-algebras
`B ⟶ B ⊕ M` over `B`.

See more: lurie-sag, Definition 25.3.1.4 -/
noncomputable abbrev derivationsOf (f : (animatedAlgebraMaps k) _⦋0⦌) : SSet.{u + 1} :=
  InfinityCat.fibre (derivations.toMap k) f

/-- The infinity-category of connective modules over an animated algebra `B`: the fibre over `B`
of the projection of pairs to their algebras.

See more: lurie-sag, Notation 25.2.1.1 -/
noncomputable abbrev modulesOver (B : (animatedAlgebras k) _⦋0⦌) : SSet.{u + 1} :=
  InfinityCat.fibre (animatedModules.toAlgebra k) B

/-- The source `A` of the map `f : A ⟶ B` of a derivation. -/
noncomputable def derivations.source (d : (derivations k : SSet.{u + 1}) _⦋0⦌) :
    (animatedAlgebras k) _⦋0⦌ :=
  (lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫
      (ihom.ev (Δ[1] : SSet.{u + 1})).app (animatedAlgebras k)).app _
    ((derivations.toMap k).app _ d)

/-- The source `A` of the map of a derivation of `f : A ⟶ B`.

See more: standard textbooks -/
noncomputable def derivationsOf.source {f : (animatedAlgebraMaps k) _⦋0⦌}
    (d : (derivationsOf f) _⦋0⦌) : (animatedAlgebras k) _⦋0⦌ :=
  derivations.source d.1

/-- The pair `(B, M)` of a derivation of `f : A ⟶ B` into `M`.

See more: lurie-sag, Definition 25.3.1.4 -/
noncomputable def derivationsOf.pair {f : (animatedAlgebraMaps k) _⦋0⦌}
    (d : (derivationsOf f) _⦋0⦌) : (animatedModules k) _⦋0⦌ :=
  (derivations.toPair k).app _ d.1

/-- A derivation `d` of a map `f : A ⟶ B` of animated algebras *exhibits a cotangent complex*
`L_{B/A}`, the module of `d`, if it is initial among the derivations of `f`.  As the derivations of
`f` are fibred in spaces over the connective `B`-modules, this says that for every such module `M`
composing with `d` identifies the maps `L_{B/A} ⟶ M` with the maps of `A`-algebras
`B ⟶ B ⊕ M` over `B`, naturally in `M`.

See more: lurie-sag, Definition 25.3.1.4 ; lurie-ha, Definition 7.3.2.14
Convention: initial is strongly initial in the fibre over f of the infinity-category of derivations; only connective modules are tested. -/
def IsCotangentComplex (f : (animatedAlgebraMaps k) _⦋0⦌)
    (d : (derivationsOf f) _⦋0⦌) : Prop :=
  InfinityCat.IsStronglyInitial d

/-- An edge `e` of derivations is a map of derivations from `d` to `d'` over the edge `s` of maps
of animated algebras, that is over a square, if it lies over `s` and has ends `d` and `d'`.

See more: standard textbooks -/
def derivations.IsMapOver (s : (animatedAlgebraMaps k) _⦋1⦌)
    {f f' : (animatedAlgebraMaps k) _⦋0⦌} (d : (derivationsOf f) _⦋0⦌)
    (d' : (derivationsOf f') _⦋0⦌)
    (e : (derivations k : SSet.{u + 1}) _⦋1⦌) : Prop :=
  (derivations.toMap k).app _ e = s ∧ (derivations k : SSet.{u + 1}).δ 1 e = d.1 ∧
    (derivations k : SSet.{u + 1}).δ 0 e = d'.1

end DerivedGeometry
