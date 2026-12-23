import Canon.AlgebraicGeometry.Group.Algebraic.Structure
import Mathlib.AlgebraicGeometry.AffineSpace

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Opposite
open scoped TensorProduct

/-- An element `a` of a ring `A` is unipotent if `a - 1` is nilpotent. For `A = M_n(k)` and `a`
in `GL_n(k)` this is: all eigenvalues of `a` are `1`, i.e. `(a - 1)^n = 0`.
Original citation: Poonen (2017), Rational points on varieties, Definition 5.4.4.
See more: Goren, Algebraic groups: Part II, 8.1; Weibel, The K-book, Chapter IV, Example 11.1.1;
Morris, Introduction to Arithmetic Groups, arXiv:math/0106063.
See more: milne-intro-shimura-varieties, p. 34, footnote 20.
Catalogue: nt-def-unipotent-element. -/
def IsUnipotent {A : Type*} [Ring A] (a : A) : Prop :=
  IsNilpotent (a - 1)

namespace AlgebraicGeometry

namespace AffineGroupScheme

variable {K : Type u} [Field K]

/-- A `K`-point `g ∈ G(K)` of a group functor on `K`-algebras is unipotent if for every `n` and
every homomorphism `ρ : G → GL_n`, the image `ρ(g) ∈ GL_n(K)` is unipotent.
`G` need not be affine nor of finite type. `K` is the field of points: `g` is a `K`-point and `ρ`
runs over homomorphisms over `K`. Poonen's notion (`u ∈ G(k̄)`, homomorphisms
`G_k̄ → (GL_n)_k̄`) is this declaration over `K̄` applied to `G_K̄`; over a field that is not
algebraically closed only `K`-points are seen (`GL_1(F_2)` is trivial). Milne's footnote 20
is the `K`-point form: `g ∈ G(k)`, one faithful, hence every, representation.
Not claimed: for affine algebraic `G` and `g ∈ G(K)`, agreement with the same condition for the
image of `g` in `G_K̄(K̄)`.
Original citation: Poonen (2017), Rational points on varieties, Definition 5.4.4.
See more: Goren, Algebraic groups: Part II, 8.1; Weibel, The K-book, Chapter IV, Example 11.1.1;
Morris, Introduction to Arithmetic Groups, arXiv:math/0106063.
See more: milne-intro-shimura-varieties, p. 34, footnote 20.
Catalogue: nt-def-unipotent-element. -/
def IsUnipotentPoint (G : CommAlgCat.{u} K ⥤ GrpCat.{u}) (g : G.obj (.of K K)) : Prop :=
  ∀ (n : ℕ) (ρ : Representation G (Fin n → K)),
    _root_.IsUnipotent (Units.val (α := Module.End (CommAlgCat.of K K)
      (CommAlgCat.of K K ⊗[K] (Fin n → K))) ((ρ.app (.of K K)).hom g))

variable {G : CommAlgCat.{u} K ⥤ GrpCat.{u}} [(G ⋙ forget GrpCat).IsCorepresentable]

/-- `N` is the radical `R(G)`: a smooth connected normal subgroup of `G` that is solvable and
contains every smooth connected normal solvable subgroup of `G`.
Original citation: Poonen (2017), Rational points on varieties, §5.6.1.
See more: Conrad, Reductive group schemes, §1.1, paragraph before Definition 1.1.11; Morris,
Introduction to Arithmetic Groups, arXiv:math/0106063.
See more: sikora-character-varieties, §2, p. 4, prose.
Catalogue: nt-def-radical-of-an-algebraic-group. -/
def SmoothConnectedNormalSubgroup.IsSolvableRadical (N : SmoothConnectedNormalSubgroup G) :
    Prop :=
  IsSolvable N.group ∧ ∀ N' : SmoothConnectedNormalSubgroup G, IsSolvable N'.group →
    ∀ R, (N'.ι.app R).hom.range ≤ (N.ι.app R).hom.range

end AffineGroupScheme

namespace GroupScheme

variable (ι : Type u) (S : Scheme.{u})

/-- The functor of points of `G_a^ι` over `S`: `T ↦ (ι → Γ(T, ⊤), +)`, written multiplicatively.
Original citation: Poonen (2017), Rational points on varieties, §5.4.1.
See more: Gille, Introduction to reductive group schemes over rings, §3.2 (Lemma 3.2.1, Remarks
3.2.2).
Catalogue: nt-def-vector-group. -/
noncomputable def vectorGroupFunctor : (Over S)ᵒᵖ ⥤ GrpCat.{u} where
  obj T := GrpCat.of (Multiplicative (ι → Γ(T.unop.left, ⊤)))
  map f := GrpCat.ofHom (AddMonoidHom.toMultiplicative (AddMonoidHom.pi fun i =>
    f.unop.left.appTop.hom.toAddMonoidHom.comp (Pi.evalAddMonoidHom _ i)))
  map_id _ := rfl
  map_comp _ _ := rfl

/-- `𝔸(ι; S)` represents `T ↦ ι → Γ(T, ⊤)` on schemes over `S`: an `S`-morphism `T → 𝔸(ι; S)` is
its family of coordinate functions.
Original citation: Poonen (2017), Rational points on varieties, §5.4.1.
See more: Gille, Introduction to reductive group schemes over rings, §3.2 (Lemma 3.2.1, Remarks
3.2.2).
Catalogue: nt-def-vector-group. -/
noncomputable def vectorGroupRepresentableBy :
    (vectorGroupFunctor ι S ⋙ forget GrpCat).RepresentableBy (𝔸(ι; S).asOver S) where
  homEquiv {T} :=
    { toFun f := Multiplicative.ofAdd fun i => f.left.appTop (AffineSpace.coord S i)
      invFun v := Over.homMk (AffineSpace.homOfVector T.hom (Multiplicative.toAdd v))
        (AffineSpace.homOfVector_over _ _)
      left_inv f := by
        refine Over.OverMorphism.ext (AffineSpace.hom_ext ?_ fun i => ?_)
        · exact (AffineSpace.homOfVector_over _ _).trans (Over.w f).symm
        · exact AffineSpace.homOfVector_appTop_coord _ _ i
      right_inv v :=
        Multiplicative.toAdd.injective
          (funext fun i => AffineSpace.homOfVector_appTop_coord _ _ i) }
  homEquiv_comp _ _ := rfl

/-- The group scheme `G_a^ι = 𝔸(ι; S)` over `S`, the group law being addition of coordinates.
Original citation: Poonen (2017), Rational points on varieties, §5.4.1.
See more: Gille, Introduction to reductive group schemes over rings, §3.2 (Lemma 3.2.1, Remarks
3.2.2).
Catalogue: nt-def-vector-group. -/
noncomputable instance : GrpObj (𝔸(ι; S).asOver S) :=
  .ofRepresentableBy _ _ (vectorGroupRepresentableBy ι S)

/-- The vector group `G_a^n = (G_a)^n` over `S`.
Original citation: Poonen (2017), Rational points on varieties, §5.4.1.
See more: Gille, Introduction to reductive group schemes over rings, §3.2 (Lemma 3.2.1, Remarks
3.2.2).
Catalogue: nt-def-vector-group. -/
noncomputable abbrev vectorGroup (n : ℕ) : Over S :=
  𝔸(ULift.{u} (Fin n); S).asOver S

variable {S} in
/-- A group scheme `G` over `S` is a vector group if it is isomorphic, as a group scheme, to
`G_a^n` for some `n ∈ ℕ`.
Original citation: Poonen (2017), Rational points on varieties, §5.4.1.
See more: Gille, Introduction to reductive group schemes over rings, §3.2 (Lemma 3.2.1, Remarks
3.2.2).
Catalogue: nt-def-vector-group. -/
def IsVectorGroup (G : Over S) [GrpObj G] : Prop :=
  ∃ (n : ℕ) (e : vectorGroup S n ≅ G), IsMonHom e.hom

variable {k : Type u} [Field k]

/-- The base change `G_k̄` of a group scheme `G` over `k` to the algebraic closure `k̄`.
Original citation: Poonen (2017), Rational points on varieties, Definition 5.4.6.
See more: Conrad, Reductive group schemes, Definition 1.1.5.
Catalogue: nt-def-unipotent-group. -/
noncomputable def algebraicClosureBaseChange (G : Over (Spec (.of k))) [GrpObj G] :
    Grp (Over (Spec (.of (AlgebraicClosure k)))) :=
  (Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap k (AlgebraicClosure k))))).mapGrp.obj
    (.mk G)

/-- A group scheme `G` over `k` is unipotent if `G_k̄` admits a composition series each of whose
successive quotients is (isomorphic to) a closed subgroup of `G_a,k̄`.
Original citation: Poonen (2017), Rational points on varieties, Definition 5.4.6.
See more: Conrad, Reductive group schemes, Definition 1.1.5.
Catalogue: nt-def-unipotent-group. -/
def IsUnipotent (G : Over (Spec (.of k))) [GrpObj G] : Prop :=
  ∃ s : CompositionSeries (algebraicClosureBaseChange G).X, ∀ i : Fin s.length,
    ∃ (H : ClosedSubgroup (vectorGroup (Spec (.of (AlgebraicClosure k))) 1))
      (q : (s.toFun i.succ).X ⟶ H.X) (_ : IsMonHom q), s.IsSuccessiveQuotient i q

end GroupScheme

end AlgebraicGeometry
