/-
Khovanov homology over an arbitrary ground ring through dotted cobordisms.
-/
import Canon.AlgebraicTopology.EulerCharacteristic
import Canon.BarNatan.DottedShifted
import Canon.BarNatan.DottedOperation
import Canon.BarNatan.DotlKob
import Canon.BarNatan.DotlOperation
import Canon.BarNatan.EulerCharacteristic
import Canon.BarNatan.TangleJones
import Canon.BarNatan.CanopolyMorphism
import Canon.BarNatan.ComplexOperation
import Canon.BarNatan.MovieCode
import Canon.BarNatan.MovieMap
import Canon.BarNatan.OrientedTangle
import Canon.BarNatan.TangleIsotopy
import Canon.BarNatan.TangleMovieMap
import Canon.BarNatan.Projectivization
import Canon.BarNatan.PlanarAlgebra
import Canon.BarNatan.TangleAlgebra
import Canon.BarNatan.UniversalTrace
import Canon.BarNatan.PlanarMorphism
import Canon.BarNatan.KhovanovHomology
import Canon.BarNatan.KobLift
import Canon.BarNatan.SphereRelation
import Canon.BarNatan.TorusRelation
import Canon.BarNatan.FourTubeRelation
import Canon.FurtherNotions.FilledMovie
import Canon.FurtherNotions.TangleMovieIsotopy
import Canon.Topology.Knot.Khovanov.BarNatan.Grading
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import Mathlib.CategoryTheory.Linear.Yoneda
import Mathlib.CategoryTheory.Skeletal

/-!
# Khovanov homology over any ground ring through dotted cobordisms

The statement of Section 11.2 of Bar-Natan's paper on the category `Cob³•/l` of dotted
cobordisms modulo its local relations, over an arbitrary commutative ring: the relations `S`,
`T` and `4Tu` hold in it, the theorems on the Khovanov bracket hold over it with their gradings,
its morphisms are combinations of disks with at most one dot, and the tautological functor of
the empty smoothing is Khovanov's topological field theory.
-/

open CategoryTheory ChangeOfRings TensorProduct

namespace BarNatan

/-- **Khovanov homology over an arbitrary ground ring through dotted cobordisms.**  Let `R` be
a commutative ring.  `Cob3Dotl R k` is the category `Cob³•/l` over `R`: its objects are the
smoothings with `k` boundary points, and its morphisms are the `R`-linear combinations of dotted
cobordisms modulo the local relations (a) to (d).  Dotted cobordisms that are embedded in the
cylinder give the same category (`EmbeddedCob3Dotl.exists_forgetsEmbedding_isEquivalence`).  The
functor `Cob3.toDotl R k` sends a cobordism to the class of the dotted cobordism without dots on
the same surface; `Free.lift ℤ` extends it to the formal combinations of cobordisms, and so to the
formal complexes of cobordisms.  `ShiftedDotted R k` is the category of the smoothings with degree
shifts `O{m}` and of the morphisms of `Cob³•/l` that have degree `0` between them, a dot having
degree `-2`.

0. Formal combinations of cobordisms that are related by `S`, by `T` or by `4Tu` become equal in
   `Cob³•/l`.  Hence there are additive functors `F k` from `Cob³/l` to `Cob³•/l` that send the
   class of a cobordism in `Cob³/l` to its class in `Cob³•/l`; they are the identity on
   smoothings, and they form a morphism of canopolies, as they respect the operations of planar
   arc diagrams.  The groups of morphisms of `Cob³•/l` are graded, by gradings `G k`, so that a
   dotted cobordism is homogeneous of its degree, in which every dot counts `-2`.  The theorems
   on the Khovanov bracket hold over `Cob³•/l`, with their degrees:
   * *Functoriality up to sign for links.*  Let `m` and `m'` be movies from the link diagram `X` to
     the link diagram `Y` that present the link cobordisms `S` and `S'` between two links with these
     diagrams.  If `S` and `S'` are isotopic, then the images under `F` of the chain maps of `m` and
     `m'` between the brackets of `X` and `Y` are homotopic up to sign.
   * *Functoriality up to sign for tangles.* Let now `m` and `m'` be movies from the tangle diagram
     `X` to the tangle diagram `Y`, which have the same ends `s`; without ends these are link
     diagrams. The image under `F` of the chain map of `m` is homogeneous, all the entries of its
     components being so, of the degree of the cobordism, which for link diagrams is its Euler
     characteristic (`FurtherNotions.two_mul_degree_eq`), plus `(n₊ - n₋)(X) - (n₊ - n₋)(Y)`: between
     the brackets with their chain objects in degree `r` shifted by `r + n₊ - n₋` it has the degree
     of the cobordism. The images of the chain maps of `m` and `m'` are homotopic up to sign if `m`
     and `m'` present isotopic cobordisms between tangles. The chain maps respect the operations of
     the canopolies: placed into the free hole of a planar arc diagram `D` with tangle diagrams in
     the other holes, `m` becomes a movie `M` with the chain map `D(Ψ, I, …, I)`, where `Ψ` is that
     of `m`; every such `M` has it (`TangleContext.IsPlaced.map_eq`). As `F` respects the
     operations, this holds for the images as well.
   * *Invariance and planar algebra.*  The Khovanov complex of an oriented tangle diagram `T`
     over dotted cobordisms, `dottedKhovanovComplex R T lo so`, is the image over `Cob³•/l` of
     the bracket of `T`, with the chain object in degree `r` shifted by `r + n₊ - n₋`; it is a
     complex over the formal direct sums of objects of `ShiftedDotted`.  A planar arc diagram
     `D` acts on such complexes by `D.dottedComplexOp`, in the manner of a tensor product of
     complexes, adding the shifts.  These operations induce a planar algebra `B` on the
     isomorphism classes (the objects of the skeleton) of the complexes modulo homotopy; there is
     a map `Φ` from oriented tangles that sends the tangle of every diagram, whatever the orders,
     to the class of its complex, so up to homotopy equivalences of degree `0` the complex is an
     invariant of the tangle; and `Φ` is a morphism of oriented planar algebras from the tangles
     to `B`.  The same holds without gradings, with `B₁` and `Φ₁`: for the operations
     `D.dotlComplexOp` on the formal complexes over `Cob³•/l` itself and for the bracket regarded
     there by the functor `toKobDotl`.
   * *Euler characteristic.*  The universal trace `τ` on `ShiftedDotted R k` has its values in
     `R ⊗ S_k`, for the skein module `S_k`, and sends the multiple `r` of the identity of `O{m}` to
     `r ⊗ q ^ m O`.  With respect to it the Euler characteristic of the Khovanov complex over
     dotted cobordisms of every oriented tangle diagram with `k` ends is `1 ⊗ J`, where `J` is the
     Jones polynomial of the diagram.
1. Every morphism of `Cob³•/l` is an `R`-linear combination of dotted cobordisms all of whose
   components are disks with at most one dot.
2. Let `O₀` be the empty smoothing, without boundary points and without loops, let `F_∅` be its
   tautological functor, which sends a smoothing `O'` to the `R`-module of the morphisms from `O₀`
   to `O'` in `Cob³•/l`, and let `F_R` be Khovanov's topological field theory with its values
   extended from `ℤ` to `R`.  On cobordisms without dots the functor `F_∅` is naturally isomorphic
   to `F_R`, by an isomorphism that sends the disks capping the loops of `O'`, dotted on the loops
   of a set `S`, to the basis vector of the state `S`, the pure tensor with `v₋` on the loops of `S`
   and `v₊` on the others; the degree of these disks is the quantum degree of that state, so the
   isomorphism respects the degrees.  Applying `F_∅` to the image over `Cob³•/l` of a formal complex
   of cobordisms without boundary points gives, naturally in the complex, the complex obtained by
   applying `F_R` to it within `Kob`; for the Khovanov bracket of a link diagram this is the
   Khovanov complex over `R`
   (`BarNatan.OrientedTangleDiagram.nonempty_kobLift_khovanovBracket_iso`).

Convention: invariance and the planar algebra are stated ungraded and graded; orders of crossings and states are quantified over; `Cob³/l` is over `ℤ`.

Catalogue: qt-cor-khovanov-homology-over-an-arbitrary-ground-ring-via-dotted-c
First proved or stated (we believe): Bar-Natan (2005), Khovanov's homology for tangles and cobordisms. -/
theorem dotted_khovanov (R : Type) [CommRing R] :
    (∀ (k : ℕ) (O O' : Free ℤ (Cob3 k)) (f g : O ⟶ O'),
      sphereRel (O := O) (O' := O') f g ∨ torusRel (O := O) (O' := O') f g ∨
          fourTubeRel (O := O) (O' := O') f g →
        let L := Free.lift ℤ (Cob3.toDotl R k)
        L.map f = L.map g) ∧
    (let A := fun k => Skeleton (KomH (Mat_ (ShiftedDotted R k)))
      let A₁ := fun k => Skeleton (KomH (Mat_ (Cob3Dotl R k)))
      ∃ (F : ∀ k, Cob3l k ⥤ Cob3Dotl R k) (_ : ∀ k, (F k).Additive)
        (_ : (∀ k, Cob3.toCob3l k ⋙ F k = Cob3.toDotl R k) ∧ IsCanopolyMorphism F)
        (G : ∀ k, HomGrading (Cob3Dotl R k))
        (_ : ∀ (k : ℕ) (O O' : Smoothing k) (C : DottedCobordism O O'),
          Cob3Dotl.homMk R C ∈ (G k).homDeg _ _ C.deg) (B : PlanarAlgebraB A)
        (Φ : ∀ s, OrientedTangle s → A s.length) (B₁ : PlanarAlgebraB A₁)
        (Φ₁ : ∀ s, OrientedTangle s → A₁ s.length)
        (τ : ∀ s : List Bool,
          Preadditive.Trace (ShiftedDotted R s.length) (R ⊗[ℤ] SkeinModule s.length)),
      (∀ so : ∀ {s : List Bool} (Z : OrientedTangleDiagram s),
          LinearOrder (Fin Z.numCrossings → Bool),
        let Ψ := fun s : List Bool =>
          (F s.length).mapMat_.mapHomologicalComplex (ComplexShape.up ℤ)
        let K := fun {s} (Z : OrientedTangleDiagram s) =>
          (Ψ s).obj ((toKob s.length).obj (khovanovBracket Z Fin.instLinearOrder (so Z))).obj
        let φ {s} {X Y : OrientedTangleDiagram s} (m : TangleMovie X Y) : K X ⟶ K Y :=
          (Ψ s).map (m.map so).hom
        let w := fun {s} (Z : OrientedTangleDiagram s) => (Z.numPositive : ℤ) - Z.numNegative
        (∀ (X Y : OrientedTangleDiagram []) (F₀ : Knot.Frame X.toCode) (F₁ : Knot.Frame Y.toCode)
          (S S' : Knot.LinkCobordism F₀.link F₁.link) (m m' : Movie X Y)
          (J J' : List (Σ Z : Σ P : Diagram.PD, P.Orientation, Knot.Frame Z)),
          m.toKnot.Represents F₀ J F₁ S → m'.toKnot.Represents F₀ J' F₁ S' → S.IsotopicB S' →
            ∃ ε : ℤˣ,
              Nonempty (Homotopy ((Ψ []).map (m.map so).hom) (ε • (Ψ []).map (m'.map so).hom))) ∧
        (∀ (s : List Bool) (X Y : OrientedTangleDiagram s) (m m' : TangleMovie X Y),
          φ m ∈ CochainComplex.homDeg (Mat_.homDeg (G s.length).homDeg) (K X) (K Y)
            (m.degree + w X - w Y) ∧
          (FurtherNotions.PresentIsotopic m m' → ∃ ε : ℤˣ, Nonempty (Homotopy (φ m) (ε • φ m'))) ∧
          ∀ (s' : List Bool) (E : TangleContext s s'),
            ∃ M : TangleMovie (E.fill X) (E.fill Y), E.IsPlaced m M ∧ M.map so = E.fillMap so m) ∧
        ∀ (s : List Bool) (T : OrientedTangleDiagram s) (lo : LinearOrder (Fin T.numCrossings)),
          let x : OrientedTangle s := Quot.mk _ T
          let C := dottedKhovanovComplex R T lo (so T)
          Φ s x = toSkeleton ⟨C⟩ ∧
            Φ₁ s x = toSkeleton ⟨(toKobDotl R s.length).obj (khovanovBracket T lo (so T))⟩ ∧
            (τ s).mat.eulerCharacteristic C = 1 ⊗ₜ T.jones) ∧
      (∀ {d ks k} (D : PlanarArcDiagram (Fin d) ks k),
        (∀ Ω, B.op D (fun i => toSkeleton (C := KomH (Mat_ (ShiftedDotted R (ks i)))) ⟨Ω i⟩) =
          toSkeleton ⟨D.dottedComplexOp Ω⟩) ∧
        ∀ Ω, B₁.op D (fun i => toSkeleton (C := KomH (Mat_ (Cob3Dotl R (ks i)))) ⟨Ω i⟩) =
          toSkeleton ⟨D.dotlComplexOp Ω⟩) ∧
      B.IsTangleMorphism Φ ∧ B₁.IsTangleMorphism Φ₁ ∧
      ∀ s, (τ s).IsUniversal ∧ ∀ (O : Smoothing s.length) (m : ℤ) (r : R),
        (τ s).toFun (ShiftedDotted.of R O m) (r • 𝟙 (ShiftedDotted.of R O m)) =
          r ⊗ₜ ((LaurentPolynomial.T m : LaurentPolynomial ℤ) • SkeinModule.mk O)) ∧
    (∀ (k : ℕ) (O O' : Smoothing k),
      Submodule.span R {x : Cob3Dotl.of R O ⟶ Cob3Dotl.of R O' |
        ∃ C : DottedCobordism O O', C.IsDisks ∧ x = Cob3Dotl.homMk R C} = ⊤) ∧
    let z : ℕ := 0
    ∀ O₀ : Smoothing z, IsEmpty O₀.Loop →
      let FO := (linearCoyoneda R (Cob3Dotl R z)).obj (Opposite.op (Cob3Dotl.of R O₀))
      let FR := (khovanovTQFT ⋙ inducedFunctor GradedModuleCatB.carrier) ⋙
        ModuleCat.extendScalars (Int.castRingHom R)
      (∃ e : Cob3.toDotl R z ⋙ FO ≅ Cob3.toCob3l z ⋙ FR,
        ∀ (O' : Smoothing z) (C : DottedCobordism O₀ O'), C.IsDisks →
          ∃ x ∈ (khovanovTQFT.obj ((Cob3.toCob3l z).obj O')).part C.deg,
            x = (Pi.single (Finset.univ.filter fun l : O'.Loop =>
              C.dots (Sum.inr (Sum.inr l)) = 1) 1 : Finset O'.Loop → ℤ) ∧
            e.hom.app O' (Cob3Dotl.homMk R (O := O₀) (O' := O') C) =
              (1 : R) ⊗ₜ[ℤ, Int.castRingHom R] x) ∧
      Nonempty (toKobDotl R z ⋙ (finiteLength (Mat_ (Cob3Dotl R z))).ι ⋙
          (Mat_.lift FO).mapHomologicalComplex (ComplexShape.up ℤ) ≅
        toKob z ⋙ kobLift FR ⋙ (finiteLength (ModuleCat R)).ι) :=
  sorry

end BarNatan
