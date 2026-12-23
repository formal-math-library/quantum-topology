/-
Tests for intersection numbers with values in the integers and in group rings.
-/
import Canon.Knot.Solvable.Statements.IntersectionNumber.Sanity
import Canon.Lemmas.Manifold3.SurgeryHomology
import Canon.Lemmas.FurtherNotions.TorusCurves
import Canon.Lemmas.MixedLemmas.HalfSolvable.HyperbolicForm
import Canon.Lemmas.MixedLemmas.HalfSolvable.RankTwoSolution
import Canon.Lemmas.MixedLemmas.HalfSolvable.SolutionClasses
import Canon.Lemmas.Topology.TwoPointFibres
import Canon.FurtherNotions.IntersectionNumber
import Canon.FurtherNotions.IntersectionNumber.Witnesses.Antipode
import Canon.FurtherNotions.IntersectionNumber.Witnesses.CyclicCover
import Canon.FurtherNotions.IntersectionNumber.Witnesses.Glide
import Mathlib.Analysis.Convex.Contractible

/-!
# Tests for intersection numbers

Integers:

* Two classes have exactly one intersection number, and the numbers are the values of a bilinear
  form, symmetric up to the sign `(-1)ᵏ`.  On closed manifolds every homomorphism to the integers is
  the intersection with a class, and on closed smooth manifolds the form is the intersection form of
  the library.
* On the torus the two circles have the number `1`, and `-1` in the other order; on the complex
  projective plane a class has the number `1` with itself; the factors of `S² × S²` form a
  hyperbolic pair.
* For straight closed curves on the torus the number is the sum of the signs of the common points.
* Open embeddings that preserve the orientation keep the intersection numbers, and the opposite
  orientation changes their sign.  Classes carried by disjoint sets have the number zero.

Group rings:

* The covering transformations form the quotient of the fundamental group, and the coefficients are
  the intersection numbers with the translates.
* Two classes of a regular covering have exactly one Wall intersection number.  The numbers are the
  values of a sesquilinear form, hermitian up to the sign `(-1)ᵏ`.
* If the covering is the identity, the numbers are the integral ones, and in a piece of the base
  that lifts to the cover they are the integers.
* The quotient of `S² × S²` by the antipodal maps has a fundamental group of two elements, and in
  its universal cover the numbers are the multiples of `1 - σ`.  There are none for the whole group
  in the place of the trivial subgroup.
* Some infinite cyclic cover has a hyperbolic pair.  Moving one of the two classes by a covering
  transformation multiplies the number by the group element or by its inverse.
* The plane has no Wall intersection numbers as the universal cover of a Möbius band.  There are
  none for a local homeomorphism that is no covering, for a covering space that is not connected,
  and for a covering that is not onto.

Laurent polynomials:

* The equivariant intersection numbers of an infinite cyclic cover are the Wall intersection numbers
  for the group of the integers.
* Two classes of an infinite cyclic cover have exactly one equivariant intersection number.  The
  numbers are hermitian, and a translation of the first class multiplies them by a power of the
  variable.
* The complement of an unknotted sphere in `S² × S²` has a connected infinite cyclic cover with a
  hyperbolic pair.
* Some compact 4-manifold with boundary has an infinite cyclic covering with a class `l`, of
  equivariant intersection number zero with itself, whose image has the number `1` with a class.
* Compact spaces are no infinite cyclic covers, and a Möbius band has no orientation: there are no
  equivariant intersection numbers then.
-/

noncomputable section

namespace FurtherNotions.WallSanity

open AlgebraicTopology CategoryTheory Manifold Module MixedLemmas TopManifold
open SingularHomology (integralH2 integralH2Map)
open SingularHomology.SphereProduct (Factor)
open scoped LaurentPolynomial Manifold Topology

/-! ### Intersection numbers -/

section General

variable {X : Type} [TopologicalSpace X] {k : ℕ} (hX : IsTopologicalManifold (k + k) X) (hk : 0 < k)
  (o : TopManifold.Orientation (k + k) X)

include hX hk

/-- **Two classes have exactly one intersection number.** -/
theorem existsUnique (x y) : ∃! m, IsIntersectionNumber o x y m :=
  IntersectionNumberSanity.existsUnique hX hk o x y

/-- **The intersection form.**  The intersection numbers are the values of a bilinear form, which is
symmetric up to the sign `(-1)ᵏ`. -/
theorem exists_bilinForm : ∃ B : LinearMap.BilinForm ℤ (((singularHomologyFunctor
    (ModuleCat.{0} ℤ) k).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of X)),
    (∀ x y, B y x = (-1) ^ k * B x y) ∧ ∀ x y m, IsIntersectionNumber o x y m ↔ m = B x y :=
  IntersectionNumberSanity.exists_bilinForm hX hk o

/-- **Poincaré duality.**  On a closed manifold every homomorphism from the middle homology to the
integers is the intersection with a class. -/
theorem exists_dualClass [CompactSpace X] (hb : ∀ p : X, p ∈ manifoldInterior (k + k) X)
    (ψ : ((singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of X) →ₗ[ℤ] ℤ) :
    ∃ x, ∀ y, IsIntersectionNumber o x y (ψ y) :=
  Wall.exists_dualClass hX hk hb o ψ

omit hX hk

/-- The opposite orientation changes the sign. -/
theorem opposite {o o' : TopManifold.Orientation (k + k) X}
    (ho : ∀ p, (o'.toFun p).val = -(o.toFun p).val) {x y m} (h : IsIntersectionNumber o x y m) :
    IsIntersectionNumber o' x y (-m) :=
  IntersectionNumberSanity.opposite ho h

end General

section Piece

variable {T X : Type} [TopologicalSpace T] [TopologicalSpace X] [T2Space X] {k : ℕ}
  {oT : TopManifold.Orientation (k + k) T} {o : TopManifold.Orientation (k + k) X} {f : C(T, X)}
  {x y : ((singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj
    (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of T)} {m : ℤ}

/-- **Open pieces.**  An orientation-preserving open embedding keeps the intersection numbers. -/
theorem openPiece (hf : Topology.IsOpenEmbedding f) (ho : oT.PreservesOn o f Set.univ)
    (h : IsIntersectionNumber oT x y m) : IsIntersectionNumber o
      ((((singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).map
        (TopCat.ofHom f)).hom x)
      ((((singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).map
        (TopCat.ofHom f)).hom y) m :=
  IntersectionNumberSanity.openPiece hf ho h

/-- **Disjoint classes** have the intersection number zero: one comes from an open piece, the other
from a space mapped to the interior outside the piece. -/
theorem disjoint (hf : Topology.IsOpenEmbedding f) (ho : oT.PreservesOn o f Set.univ)
    (h : IsIntersectionNumber oT x y m) {S : Type} [TopologicalSpace S] (s : C(S, X))
    (hs : ∀ u, s u ∈ manifoldInterior (k + k) X) (hsf : ∀ u, s u ∉ Set.range f) (z) :
    IsIntersectionNumber o
      ((((singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).map
        (TopCat.ofHom f)).hom x)
      ((((singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).map
        (TopCat.ofHom s)).hom z) 0 :=
  IntersectionNumberSanity.disjoint hf ho h s hs hsf z

end Piece

section Closed

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I 1 M] [BoundarylessManifold I M] [T2Space M] [CompactSpace M]
  [SecondCountableTopology M] {k : ℕ}

/-- **Closed manifolds.**  On a closed oriented smooth manifold the intersection numbers are the
values of the intersection form `Q`, for the orientation represented by the fundamental cycles. -/
theorem isIntersectionNumber_iff (hk : 0 < k) {o : Manifold.Orientation I M}
    {Q : LinearMap.BilinForm ℤ (((singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of M))} (hQ : IsHomologyIntersectionForm o Q) :
    ∃ o' : TopManifold.Orientation (k + k) M,
      (∀ z, IsFundamentalCycle o
          (singularChainPush (k + k) (interiorInclusion (k + k) M) z) →
        ∀ p, relChainClass {p}ᶜ (k + k) z = (o'.toFun p).val) ∧
      ∀ x y m, IsIntersectionNumber o' x y m ↔ m = Q x y :=
  IntersectionNumberSanity.isIntersectionNumber_iff hk hQ

end Closed

/-- **The torus.**  With its standard orientation the two circles have the intersection number `1`,
and `-1` in the other order. -/
theorem torus : ∃ o : TopManifold.Orientation (1 + 1) (FlatTorus 2),
    (∀ z, IsFundamentalCycle (FlatTorus.orientation 2)
        (singularChainPush (1 + 1) (interiorInclusion (1 + 1) (FlatTorus 2)) z) →
      ∀ p, relChainClass {p}ᶜ (1 + 1) z = (o.toFun p).val) ∧
    (∀ x y m, IsIntersectionNumber o x y m ↔ m = FlatTorus.homologyForm x y) ∧
    IsIntersectionNumber o FlatTorus.circleOne FlatTorus.circleTwo 1 ∧
    IsIntersectionNumber o FlatTorus.circleTwo FlatTorus.circleOne (-1) :=
  IntersectionNumberSanity.torus

/-- **Common points, counted with signs.**  An integral matrix `M` with determinant other than zero
maps the two circles of the torus to transverse closed curves.  The signs of the common points of
these curves add up to the intersection number of their classes. -/
theorem signedCount {M : Matrix (Fin 2) (Fin 2) ℤ} (hM : M.det ≠ 0) :
    ∃ o : TopManifold.Orientation (1 + 1) (FlatTorus 2),
      (∀ (x y : Wall.H 1 (FlatTorus 2)) m, IsIntersectionNumber o x y m ↔
        m = FlatTorus.homologyForm x y) ∧
      Transverse (𝓡 1) (𝓡 1) (𝓡 2) (fun s : FlatTorus 1 => FlatTorus.matrixMap M ![s 0, 0])
        (fun t : FlatTorus 1 => FlatTorus.matrixMap M ![0, t 0]) ∧
      IsIntersectionNumber o (Wall.push (FlatTorus.matrixContinuousMap M) FlatTorus.circleOne)
        (Wall.push (FlatTorus.matrixContinuousMap M) FlatTorus.circleTwo)
        (intersectionNumber (FlatTorus.orientation 1) (FlatTorus.orientation 1)
          (FlatTorus.orientation 2) (fun s : FlatTorus 1 => FlatTorus.matrixMap M ![s 0, 0])
          fun t : FlatTorus 1 => FlatTorus.matrixMap M ![0, t 0]) :=
  have ⟨o, _, h, _⟩ := torus
  have hM := TorusCurves.transverse_and_intersectionNumber hM
  ⟨o, h, hM.1, (h _ _ _).2 hM.2⟩

/-- **The complex projective plane.**  A class has the intersection number `1` with itself. -/
theorem projectivePlane : ∃ (o : TopManifold.Orientation (2 + 2) Kirby.ProjectivePlane) (x : _),
    IsIntersectionNumber o x x 1 :=
  IntersectionNumberSanity.projectivePlane

/-- **The product of two spheres.**  Some basis of the second homology of `S² × S²` is a hyperbolic
pair. -/
theorem sphereProduct : ∃ (o : TopManifold.Orientation (2 + 2) (Factor × Factor))
    (x y : integralH2 (Factor × Factor)), IsIntersectionNumber o x x 0 ∧
      IsIntersectionNumber o y y 0 ∧ IsIntersectionNumber o x y 1 ∧
      ∀ z, ∃ m n : ℤ, z = m • x + n • y :=
  Wall.SphereProduct.exists_hyperbolicPair

/-! ### Wall intersection numbers -/

section Cover

variable {E X : Type} [TopologicalSpace E] [TopologicalSpace X] {k : ℕ}
  {o : TopManifold.Orientation (k + k) E} {p : C(E, X)} {e₀ : E}
  {N : Subgroup (FundamentalGroup.Concat X (p e₀))} [N.Normal] [PathConnectedSpace E]
  (hp : IsNormalCovering p) (hs : Function.Surjective p)
  (ho : ∃ o' : TopManifold.Orientation (k + k) X, ∀ e, ∃ U ∈ 𝓝 e, o.PreservesOn o' p U)
  (hN : (FundamentalGroup.Concat.map p rfl).range = N)

include hp hs ho hN

/-- **The group of the covering.**  The covering transformations form the group `π₁(X)/N`, and the
coefficients of the Wall intersection number are the intersection numbers with the translates. -/
theorem exists_deckGroup : ∃ φ : deckTransformations p ≃* FundamentalGroup.Concat X (p e₀) ⧸ N,
    ∀ x y f, Wall.IsIntersectionNumber o p N x y f ↔ ∀ τ : deckTransformations p,
      IsIntersectionNumber o x (Wall.push (τ.1 : C(E, E)) y) (f.coeff (φ τ)) :=
  have ⟨φ, hφ⟩ := Wall.exists_deckMulEquiv hp hN
  ⟨φ, fun _ _ _ => Wall.isIntersectionNumber_iff hp hs ho hN hφ⟩

variable (hE : IsTopologicalManifold (k + k) E) (hX : IsTopologicalManifold (k + k) X) (hk : 0 < k)

include hE hX hk

/-- **Two classes of a regular covering have exactly one Wall intersection number.** -/
theorem existsUnique_wall (x y) : ∃! f, Wall.IsIntersectionNumber o p N x y f := by
  have := hX.t2Space
  obtain ⟨Λ, hΛ⟩ := Wall.exists_form (N := N) hE hk hp hs ho hN
  exact ⟨Λ x y, (hΛ _ _ _).2 rfl, fun f => (hΛ _ _ _).1⟩

/-- **The Wall form** of a regular covering.  The numbers are the values of a biadditive form `λ`.
If the covering transformation `τ` is the element `a` of `π₁(X)/N`, then `λ(τx, y) = a λ(x, y)` and
`λ(x, τy) = λ(x, y) a⁻¹`, and `λ(y, x)` is `(-1)ᵏ` times the conjugate of `λ(x, y)`. -/
theorem exists_wallForm : ∃ Λ : Wall.H k E →+ Wall.H k E →+
      MonoidAlgebra ℤ (FundamentalGroup.Concat X (p e₀) ⧸ N),
    (∀ x y f, Wall.IsIntersectionNumber o p N x y f ↔ f = Λ x y) ∧
    (∀ (τ : deckTransformations p) (γ : Path e₀ (τ.1 e₀)) x y,
      Λ (Wall.push (τ.1 : C(E, E)) x) y = .single (FundamentalGroup.Concat.mk
        ((γ.map p.continuous).cast rfl (congrFun τ.2 e₀).symm)) 1 * Λ x y ∧
      Λ x (Wall.push (τ.1 : C(E, E)) y) = Λ x y * .single (FundamentalGroup.Concat.mk
        ((γ.map p.continuous).cast rfl (congrFun τ.2 e₀).symm))⁻¹ 1) ∧
    ∀ x y a, (Λ y x).coeff a = (-1) ^ k * (Λ x y).coeff a⁻¹ := by
  have := hX.t2Space
  obtain ⟨Λ, hΛ⟩ := Wall.exists_form (N := N) hE hk hp hs ho hN
  exact ⟨Λ, hΛ, fun τ γ x y =>
    have h := ((hΛ x y _).2 rfl).translate hE hX hk τ γ
    ⟨((hΛ _ _ _).1 h.1).symm, ((hΛ _ _ _).1 h.2).symm⟩,
    fun x y => ((hΛ x y _).2 rfl).symm hE hX hk ((hΛ y x _).2 rfl)⟩

omit hX in
/-- **A piece of the base that lifts.**  Let `s` embed the manifold `T` as an open subset of the
cover that the covering map embeds in the base.  Two classes of `T` with the intersection number `m`
have the Wall intersection number `m`. -/
theorem wall_piece {T : Type} [TopologicalSpace T] (hT : IsTopologicalManifold (k + k) T)
    {s : C(T, E)} (hs' : Topology.IsOpenEmbedding s) (hi : Function.Injective (p ∘ s))
    {oT : TopManifold.Orientation (k + k) T} (hoT : oT.PreservesOn o s Set.univ) {x y m}
    (h : IsIntersectionNumber oT x y m) :
    Wall.IsIntersectionNumber o p N (Wall.push s x) (Wall.push s y) (.single 1 m) :=
  have := hE.t2Space
  Wall.isIntersectionNumber_piece hp hs ho hN hT hk hs' hi hoT h

end Cover

/-- **The trivial group.**  If the cover is the base itself, the Wall intersection number is the
intersection number. -/
theorem wall_id {X : Type} [TopologicalSpace X] [T2Space X] [PathConnectedSpace X] {k : ℕ}
    (o : TopManifold.Orientation (k + k) X) (e₀ : X) (x y f) :
    Wall.IsIntersectionNumber o (.id X) (e₀ := e₀) ⊤ x y f ↔
      IsIntersectionNumber o x y (f.coeff 1) := by
  have hp : IsNormalCovering (ContinuousMap.id X) :=
    ⟨(Homeomorph.refl X).isCoveringMap, fun x y h => ⟨1, rfl, h⟩⟩
  have hN : (FundamentalGroup.Concat.map (.id X) (rfl : e₀ = e₀)).range = ⊤ := by
    refine MonoidHom.range_eq_top.2 ?_
    rintro ⟨⟨l⟩⟩
    exact ⟨.mk l, Wall.map_mk (p := .id X) l⟩
  obtain ⟨φ, h⟩ := exists_deckGroup (o := o) (p := .id X) (e₀ := e₀) (N := ⊤) hp
    Function.surjective_id ⟨o, fun _ => ⟨Set.univ, Filter.univ_mem, preservesOn_id o Set.univ⟩⟩ hN
  refine (h x y f).trans ⟨fun h => ?_, fun h τ => ?_⟩
  · have h1 := h 1
    rw [map_one] at h1
    exact Wall.push_id y ▸ h1
  · obtain rfl : τ = 1 := Subtype.ext (Homeomorph.ext (congrFun τ.2))
    rw [map_one]
    exact (Wall.push_id y).symm ▸ h

/-- **The universal cover of a closed 4-manifold with a fundamental group of two elements**, the
quotient of `S² × S²` by the antipodal maps.  Two classes with the intersection number `m` have the
Wall intersection number `m (1 - σ)`, where `σ` is the group element other than `1`. -/
theorem wall_antipode : ∃ (X : Type) (_ : TopologicalSpace X) (p : C(Factor × Factor, X))
    (e₀ : Factor × Factor) (σ : FundamentalGroup.Concat X (p e₀)), CompactSpace X ∧
      IsTopologicalManifold (2 + 2) X ∧ (∀ q q', p q = p q' ↔ q' = q ∨ q' = (-q.1, -q.2)) ∧
      σ ≠ 1 ∧ (∀ a, a = 1 ∨ a = σ) ∧
      ∀ (o : TopManifold.Orientation (2 + 2) (Factor × Factor)) {x y m},
        IsIntersectionNumber o x y m →
          Wall.IsIntersectionNumber o p (e₀ := e₀) ⊥ x y (.single 1 m - .single σ m) :=
  Wall.SphereProduct.exists_isIntersectionNumber_antipode

/-- **The wrong subgroup.**  As the universal cover of its quotient by the antipodal maps, `S² × S²`
does not belong to the whole fundamental group, and there are no Wall intersection numbers for the
whole group. -/
theorem wall_antipode_top : ∃ (X : Type) (_ : TopologicalSpace X) (p : C(Factor × Factor, X))
    (e₀ : Factor × Factor) (o : TopManifold.Orientation (2 + 2) (Factor × Factor)),
      IsNormalCovering p ∧ Function.Surjective p ∧
      (∃ o' : TopManifold.Orientation (2 + 2) X, ∀ e, ∃ U ∈ 𝓝 e, o.PreservesOn o' p U) ∧
      ∀ x y f, ¬ Wall.IsIntersectionNumber o p (e₀ := e₀) ⊤ x y f := by
  obtain ⟨X, _, p, e₀, σ, -, -, -, hσ, -, h⟩ := wall_antipode
  obtain ⟨o, x, -, hx, -⟩ := sphereProduct
  obtain ⟨hp, hs, -, ho, hN, -⟩ := h o hx
  refine ⟨X, _, p, e₀, o, hp, hs, ho, fun _ _ _ hf => hσ (Subgroup.mem_bot.1 (hN ▸ ?_))⟩
  exact hf.2.2.2.2.1 ▸ Subgroup.mem_top σ

/-- **A connected infinite cyclic cover with a hyperbolic pair.**  The base is an open subset of
`S² × S²`, the complement of an unknotted sphere.  The covering transformation `τ` is an element `σ`
of infinite order in the group `π₁(W)/N`.  Moving the first class by `τ` multiplies the Wall
intersection number by `σ`, and moving the second class multiplies it by the inverse. -/
theorem wall_hyperbolic : ∃ (W : TopologicalSpace.Opens (Factor × Factor)) (E : Type)
    (_ : TopologicalSpace E) (p : C(E, W)) (o : TopManifold.Orientation (2 + 2) E)
    (x y : integralH2 E) (e₀ : E) (N : Subgroup (FundamentalGroup.Concat W (p e₀))) (_ : N.Normal)
    (τ : deckTransformations p) (σ : FundamentalGroup.Concat W (p e₀) ⧸ N),
      IsTopologicalManifold (2 + 2) E ∧
      (∀ (n : ℤ) (γ : Path e₀ ((τ ^ n).1 e₀)), σ ^ n = FundamentalGroup.Concat.mk
        ((γ.map p.continuous).cast rfl (congrFun (τ ^ n).2 e₀).symm)) ∧
      (∀ n : ℤ, σ ^ n = 1 → n = 0) ∧
      Wall.IsIntersectionNumber o p N x x 0 ∧ Wall.IsIntersectionNumber o p N y y 0 ∧
      Wall.IsIntersectionNumber o p N x y 1 ∧
      Wall.IsIntersectionNumber o p N (integralH2Map (τ.1 : C(E, E)) x) y (.single σ 1) ∧
      Wall.IsIntersectionNumber o p N x (integralH2Map (τ.1 : C(E, E)) y) (.single σ⁻¹ 1) :=
  Wall.exists_wallPair

/-- **No orientation.**  The plane is the universal cover of a Möbius band, but there are no Wall
intersection numbers. -/
theorem wall_moebius :
    ∃ (X : Type) (_ : TopologicalSpace X) (p : C(EuclideanSpace ℝ (Fin (1 + 1)), X))
      (e₀ : EuclideanSpace ℝ (Fin (1 + 1))) (N : Subgroup (FundamentalGroup.Concat X (p e₀)))
      (_ : N.Normal), IsTopologicalManifold (1 + 1) X ∧ IsNormalCovering p ∧
      Function.Surjective p ∧ (FundamentalGroup.Concat.map p rfl).range = N ∧ N = ⊥ ∧
      ∀ (o : TopManifold.Orientation (1 + 1) (EuclideanSpace ℝ (Fin (1 + 1)))) x y f,
        ¬ Wall.IsIntersectionNumber o p N x y f := by
  obtain ⟨X, _, p, t, hX, hp, h⟩ := Wall.exists_moebius
  refine ⟨X, _, p, 0, ⊥, inferInstance, hX, Wall.isNormalCovering hp, hp.2.1, Wall.range_eq_bot,
    rfl, fun o x y f hf => h o ?_⟩
  obtain ⟨-, -, -, ⟨o', ho'⟩, -⟩ := hf
  exact Wall.preservesOn_deck isTopologicalManifold_euclideanSpace hX hp.1.isLocalHomeomorph ho'
    ⟨t, hp.comp_eq⟩

/-- **No covering.**  The plane without a half-line is mapped onto an open annulus.  The map is a
homeomorphism near every point and keeps the orientation, but it is no covering, and there are no
Wall intersection numbers. -/
theorem wall_slitPlane : ∃ (E X : Type) (_ : TopologicalSpace E) (_ : TopologicalSpace X)
    (p : C(E, X)) (e₀ : E) (o : TopManifold.Orientation (1 + 1) E),
      IsTopologicalManifold (1 + 1) X ∧ IsLocalHomeomorph p ∧ Function.Surjective p ∧
      PathConnectedSpace E ∧
      (∃ o' : TopManifold.Orientation (1 + 1) X, ∀ e, ∃ U ∈ 𝓝 e, o.PreservesOn o' p U) ∧
      (FundamentalGroup.Concat.map p (rfl : p e₀ = p e₀)).range = ⊥ ∧
      ∀ x y f, ¬ Wall.IsIntersectionNumber o p (e₀ := e₀) ⊥ x y f := by
  have hE : IsTopologicalManifold (1 + 1) Wall.Plane := isTopologicalManifold_euclideanSpace
  have : ConnectedSpace ↥(manifoldInterior (1 + 1) Wall.Plane) :=
    isConnected_iff_connectedSpace.1 (manifoldInterior_euclideanSpace _ ▸ isConnected_univ)
  let s := Wall.shift 2⁻¹
  have hs : ∀ v, (s * s) v 0 = v 0 ∧ (s * s) v 1 = v 1 + 1 := fun v => by
    rw [Homeomorph.mul_apply, Wall.shift_shift]
    norm_num [Wall.shift]
  obtain ⟨X, _, p, hX, hp⟩ := Wall.exists_cyclicCover (n := 1 + 1) hE (t := s * s)
    (h := fun v : Wall.Plane => v 1) (by fun_prop) fun v => (hs v).2
  have hps : ∀ v, p ((s * s) v) = p v := congrFun hp.comp_eq
  obtain ⟨o₁, -⟩ := exists_opposite_euclidean_orientations (1 + 1)
  obtain ⟨o', -⟩ := Wall.exists_orientation_base (o := o₁) hE hX (Wall.isNormalCovering hp) hp.2.1
    fun τ => by
      obtain ⟨m, hm⟩ := (hp.comp_eq_iff_mem_zpowers _).1 τ.2
      exact (((Commute.refl s).mul_zpow m).symm.trans hm) ▸ Wall.preservesOn_mul_self o₁ (s ^ m)
  let V : Set Wall.Plane := {v | v 1 ≠ 0 ∨ 0 < v 0}
  have hi (i) : Continuous fun v : Wall.Plane => v i := by fun_prop
  have hV : IsOpen V := (isOpen_ne_fun (hi 1) continuous_const).union
    (isOpen_lt continuous_const (hi 0))
  let c (a b : ℝ) : Wall.Plane := !₂[a, b]
  have hc : StarConvex ℝ (c 1 0) V := by
    intro v hv a b ha hb hab
    rcases hb.eq_or_lt with rfl | hb
    · exact Or.inr (by simp [c, (add_zero a).symm.trans hab])
    · exact hv.imp (fun h => by simp [c, h, hb.ne']) fun h => by
        simpa [c] using add_pos_of_nonneg_of_pos ha (mul_pos hb h)
  have := hc.contractibleSpace ⟨c 1 0, Or.inr (by simp [c])⟩
  let q : C(V, X) := p.comp ⟨Subtype.val, continuous_subtype_val⟩
  have hq : IsLocalHomeomorph q :=
    hp.1.isLocalHomeomorph.comp hV.isOpenEmbedding_subtypeVal.isLocalHomeomorph
  obtain ⟨o, ho⟩ := Wall.exists_orientation_cover
    (hE.of_isOpenEmbedding hV.isOpenEmbedding_subtypeVal) hX hq o'
  refine ⟨V, X, _, _, q, ⟨c 1 0, Or.inr (by simp [c])⟩, o, hX, hq, fun x => ?_, inferInstance,
    ⟨o', ho⟩, Wall.range_eq_bot, fun x y f hf => ?_⟩
  · obtain ⟨v, rfl⟩ := hp.2.1 x
    by_cases hv : v 1 = 0
    · exact ⟨⟨(s * s) v, Or.inl (by rw [(hs v).2, hv]; norm_num)⟩, hps v⟩
    · exact ⟨⟨v, Or.inl hv⟩, rfl⟩
  · obtain ⟨τ, hτ, h⟩ := hf.1.exists_deck ⟨c 1 1, Or.inl (by simp [c])⟩
      ⟨(s * s) (c 1 1), Or.inl (by rw [(hs _).2]; norm_num [c])⟩ (hps _).symm
    have h1 := congrFun (hp.1.eq_of_comp_eq (continuous_subtype_val.comp τ.continuous)
      ((s * s).continuous.comp continuous_subtype_val) (hτ.trans (funext fun v => (hps v).symm))
      _ (congrArg Subtype.val h)) ⟨c (-1) (-1), Or.inl (by simp [c])⟩
    have h2 := (τ ⟨c (-1) (-1), Or.inl (by simp [c])⟩).2
    rw [show (τ _).1 = _ from h1] at h2
    rcases h2 with h2 | h2
    · exact h2 (((hs _).2).trans (by simp [c]))
    · exact h2.not_ge (((hs _).1).trans_le (by simp [c]))

/-- **Two sheets.**  Two copies of `S² × S²` are a regular covering of `S² × S²`, but not a
connected one, and there are no Wall intersection numbers. -/
theorem wall_twoSheets : ∃ (p : C((Factor × Factor) × Bool, Factor × Factor)) (e₀ : _)
    (o : TopManifold.Orientation (2 + 2) ((Factor × Factor) × Bool)),
      IsNormalCovering p ∧ Function.Surjective p ∧
      (∃ o' : TopManifold.Orientation (2 + 2) (Factor × Factor),
        ∀ e, ∃ U ∈ 𝓝 e, o.PreservesOn o' p U) ∧
      (FundamentalGroup.Concat.map p (rfl : p e₀ = p e₀)).range = ⊤ ∧
      ∀ x y f, ¬ Wall.IsIntersectionNumber o p (e₀ := e₀) ⊤ x y f := by
  have hX : IsTopologicalManifold (2 + 2) (Factor × Factor) := SphereProduct.isTopologicalManifold
  have := SphereProduct.simplyConnectedSpace
  have hp := isCoveringMap_fst_of_discreteTopology (B := Factor × Factor) Bool
  obtain ⟨o', -⟩ := sphereProduct
  obtain ⟨o, ho⟩ := Wall.exists_orientation_cover
    (Wall.isTopologicalManifold_of_isLocalHomeomorph hX hp.isLocalHomeomorph) hX
    hp.isLocalHomeomorph o'
  let e (b : Bool) : (Factor × Factor) × Bool := ((SphereProduct.pole, SphereProduct.pole), b)
  refine ⟨.fst, e true, o, ⟨hp, fun e e' h => ⟨(Homeomorph.refl _).prodCongr
    (Equiv.swap e.2 e'.2).toHomeomorphOfDiscrete, rfl, Prod.ext h (Equiv.swap_apply_left _ _)⟩⟩,
    Prod.fst_surjective, ⟨o', ho⟩, eq_top_iff.2 fun a _ => ?_, fun x y f hf => ?_⟩
  · rw [show a = 1 from MulOpposite.unop_injective (Subsingleton.elim _ _)]
    exact one_mem _
  · have := hf.2.2.1
    exact Bool.noConfusion (PreconnectedSpace.constant inferInstance continuous_snd
      (x := e true) (y := e false))

/-- **One of two components.**  `S² × S²` is a covering of two copies of `S² × S²`, but not onto,
and there are no Wall intersection numbers. -/
theorem wall_notOnto : ∃ (p : C(Factor × Factor, (Factor × Factor) × Bool)) (e₀ : _)
    (o : TopManifold.Orientation (2 + 2) (Factor × Factor)), IsNormalCovering p ∧
      (∃ o' : TopManifold.Orientation (2 + 2) ((Factor × Factor) × Bool),
        ∀ e, ∃ U ∈ 𝓝 e, o.PreservesOn o' p U) ∧
      (FundamentalGroup.Concat.map p (rfl : p e₀ = p e₀)).range = ⊥ ∧
      ∀ x y f, ¬ Wall.IsIntersectionNumber o p (e₀ := e₀) ⊥ x y f := by
  have hE : IsTopologicalManifold (2 + 2) (Factor × Factor) := SphereProduct.isTopologicalManifold
  have := SphereProduct.simplyConnectedSpace
  have hq := (isCoveringMap_fst_of_discreteTopology (B := Factor × Factor) Bool).isLocalHomeomorph
  have hX := Wall.isTopologicalManifold_of_isLocalHomeomorph hE hq
  let p : C(Factor × Factor, (Factor × Factor) × Bool) := ⟨fun e => (e, true), by fun_prop⟩
  have hp : IsCoveringMap p := isLocalHomeomorph_iff_isCoveringMap.1
    (Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap p.continuous
      (Prod.mk_left_injective true) fun U hU =>
        (Set.prod_singleton (s := U)) ▸ hU.prod (isOpen_discrete {true})).isLocalHomeomorph
  obtain ⟨o₁, -⟩ := sphereProduct
  obtain ⟨o', -⟩ := Wall.exists_orientation_cover hX hE hq o₁
  obtain ⟨o, ho⟩ := Wall.exists_orientation_cover hE hX hp.isLocalHomeomorph o'
  let e : Factor × Factor := (SphereProduct.pole, SphereProduct.pole)
  refine ⟨p, e, o, ⟨hp, fun e e' h => ⟨1, rfl, congrArg Prod.fst h⟩⟩, ⟨o', ho⟩, Wall.range_eq_bot,
    fun x y f hf => ?_⟩
  obtain ⟨e', he'⟩ := hf.2.1 (e, false)
  exact Bool.noConfusion (congrArg Prod.snd he')

/-! ### Equivariant intersection numbers -/

section Cyclic

variable {E X : Type} [TopologicalSpace E] [TopologicalSpace X] {k : ℕ} {p : C(E, X)} {t : E ≃ₜ E}
  {o : TopManifold.Orientation (k + k) E} {x y : ((singularHomologyFunctor (ModuleCat.{0} ℤ)
    k).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of E)} {f : ℤ[T;T⁻¹]}

/-- **A compact space is no infinite cyclic cover**, and has no equivariant intersection numbers. -/
theorem not_equivariant_of_compactSpace [T1Space X] [CompactSpace E] :
    ¬ IsEquivariantIntersectionNumber o p t x y f :=
  fun h => h.1.not_compactSpace inferInstance

/-- **The group of the integers.**  For an infinite cyclic covering the group `π₁(X)/N` consists of
the powers of the class of the generator `t`.  The equivariant intersection numbers are the Wall
intersection numbers, with the powers of the variable in the place of the group elements. -/
theorem equivariant_iff_wall {e₀ : E} {N : Subgroup (FundamentalGroup.Concat X (p e₀))} [N.Normal]
    (hp : IsInfiniteCyclicCovering p t) (hN : (FundamentalGroup.Concat.map p rfl).range = N) :
    ∃ φ : Multiplicative ℤ ≃* FundamentalGroup.Concat X (p e₀) ⧸ N,
      (∀ (n : ℤ) (τ : deckTransformations p), τ.1 = t ^ n → ∀ γ : Path e₀ (τ.1 e₀),
        φ (.ofAdd n) = FundamentalGroup.Concat.mk
          ((γ.map p.continuous).cast rfl (congrFun τ.2 e₀).symm)) ∧
      ∀ {o : TopManifold.Orientation (k + k) E} {x y} {f : ℤ[T;T⁻¹]} {g},
        (∀ n : ℤ, g.coeff (φ (.ofAdd n)) = f.coeff n) →
          (IsEquivariantIntersectionNumber o p t x y f ↔ Wall.IsIntersectionNumber o p N x y g) :=
  Wall.exists_intMulEquiv hp hN

variable (hE : IsTopologicalManifold (k + k) E) (hX : IsTopologicalManifold (k + k) X) (hk : 0 < k)

include hE hX hk

/-- **Two classes of an infinite cyclic cover have exactly one equivariant intersection number.** -/
theorem existsUnique_equivariant (hp : IsInfiniteCyclicCovering p t)
    (ho : ∃ o' : TopManifold.Orientation (k + k) X, ∀ e, ∃ U ∈ 𝓝 e, o.PreservesOn o' p U) (x y) :
    ∃! f, IsEquivariantIntersectionNumber o p t x y f := by
  have := hX.t2Space
  obtain ⟨m, hm, -⟩ := existsUnique hE hk o x y
  obtain ⟨f, hf⟩ := exists_isEquivariantIntersectionNumber hp ho hm
  exact ⟨f, hf, fun g hg => AddMonoidAlgebra.ext (Finsupp.ext fun n =>
    (hg.2.2 n).eq hE hk (hf.2.2 n))⟩

/-- **The laws**: `λ(tᵐ x, y) = tᵐ λ(x, y)`, and `λ(y, x)` is `(-1)ᵏ` times the conjugate of
`λ(x, y)`. -/
theorem equivariant_laws (h : IsEquivariantIntersectionNumber o p t x y f) :
    (∀ m : ℤ, IsEquivariantIntersectionNumber o p t
      (Wall.push ((t ^ m : E ≃ₜ E) : C(E, E)) x) y (.T m * f)) ∧
    ∀ g, IsEquivariantIntersectionNumber o p t y x g ↔
      g = (-1 : ℤ) ^ k • LaurentPolynomial.invert f := by
  refine ⟨h.translate_left hE hX hk, fun g => ⟨h.symm hE hX hk, ?_⟩⟩
  rintro rfl
  obtain ⟨g, hg, -⟩ := existsUnique_equivariant hE hX hk h.1 h.2.1 y x
  exact h.symm hE hX hk hg ▸ hg

end Cyclic

/-- **No orientation.**  The plane is an infinite cyclic cover of a Möbius band, but there are no
equivariant intersection numbers. -/
theorem equivariant_moebius :
    ∃ (X : Type) (_ : TopologicalSpace X) (p : C(EuclideanSpace ℝ (Fin (1 + 1)), X))
      (t : EuclideanSpace ℝ (Fin (1 + 1)) ≃ₜ EuclideanSpace ℝ (Fin (1 + 1))),
    IsTopologicalManifold (1 + 1) X ∧ IsInfiniteCyclicCovering p t ∧
      ∀ (o : TopManifold.Orientation (1 + 1) (EuclideanSpace ℝ (Fin (1 + 1)))) x y f,
        ¬ IsEquivariantIntersectionNumber o p t x y f := by
  obtain ⟨X, _, p, t, hX, hp, h⟩ := Wall.exists_moebius
  refine ⟨X, _, p, t, hX, hp, fun o x y f hf => h o ?_⟩
  obtain ⟨-, ⟨o', ho'⟩, -⟩ := hf
  exact Wall.preservesOn_deck isTopologicalManifold_euclideanSpace hX hp.1.isLocalHomeomorph ho'
    ⟨t, hp.comp_eq⟩

/-- **A connected infinite cyclic cover with a hyperbolic pair.**  The base is an open subset of
`S² × S²`, the complement of an unknotted sphere.  Moving the first class by the generator
multiplies the number by the variable, and moving the second class multiplies it by the inverse. -/
theorem hyperbolic : ∃ (W : TopologicalSpace.Opens (Factor × Factor)) (E : Type)
    (_ : TopologicalSpace E) (p : C(E, W)) (t : E ≃ₜ E) (o : TopManifold.Orientation (2 + 2) E)
    (x y : integralH2 E), IsTopologicalManifold (2 + 2) E ∧
      IsEquivariantIntersectionNumber o p t x x 0 ∧ IsEquivariantIntersectionNumber o p t y y 0 ∧
      IsEquivariantIntersectionNumber o p t x y 1 ∧
      IsEquivariantIntersectionNumber o p t (integralH2Map (t : C(E, E)) x) y (.T 1) ∧
      IsEquivariantIntersectionNumber o p t x (integralH2Map (t : C(E, E)) y) (.T (-1)) :=
  Wall.exists_equivariantPair

/-- **An infinite cyclic cover of a compact 4-manifold with boundary.**  A class `l` of the cover
has equivariant intersection number zero with itself, and its image has the intersection number `1`
with a class `d` and zero with itself. -/
theorem exists_compact : ∃ (W E : Type) (_ : TopologicalSpace W)
    (_ : TopologicalSpace E) (p : C(E, W)) (t : E ≃ₜ E) (o : TopManifold.Orientation (2 + 2) W)
    (o' : TopManifold.Orientation (2 + 2) E) (l : HalfSolvable.H₂ E) (d : HalfSolvable.H₂ W),
      CompactSpace W ∧ IsTopologicalManifold (2 + 2) W ∧ (boundary 4 W).Nonempty ∧
        IsEquivariantIntersectionNumber o' p t l l 0 ∧
        IsIntersectionNumber o (HalfSolvable.push₂ p l) d 1 ∧
        IsIntersectionNumber o (HalfSolvable.push₂ p l) (HalfSolvable.push₂ p l) 0 := by
  obtain ⟨K, T, W, _, i, hT, hi, hr⟩ := HalfSolvable.exists_isSolution_one_finrank_two
  obtain ⟨e⟩ := T.isDehnSurgery_zeroSurgerySpace.nonempty_homologyOne_addEquiv_int hT
  obtain ⟨o⟩ : Nonempty (TopManifold.Orientation (2 + 2) W) := hi.1.1.2.2.1
  have hW : IsTopologicalManifold (2 + 2) W := hi.1.1.1
  have hc : CompactSpace W := hi.1.1.2.1
  obtain ⟨E, _, p, t, o', k, l, d, hp, hll, hld, hk⟩ :=
    HalfSolvable.exists_coverClasses_of_isSolution one_pos hi e o
  obtain rfl : k = 1 := by
    rw [finrank, hk] at hr
    have : 2 * k = 2 := by exact_mod_cast hr
    omega
  have h1 : IsIntersectionNumber o (HalfSolvable.push₂ p (l 0)) (d 0) 1 := hld 0 0
  refine ⟨W, E, _, _, p, t, o, o', l 0, d 0, hc, hW, ?_, hll 0 0, h1,
    HalfSolvable.isIntersectionNumber_push_zero hW (hll 0 0) h1 ((hll 0 0).2.2 0)⟩
  obtain ⟨⟨-, -, -, hb, -⟩, -⟩ := hi
  exact hb ▸ ⟨i (T.newTorus (⟨0, by simp⟩, 1)), _, rfl⟩

end FurtherNotions.WallSanity

end
