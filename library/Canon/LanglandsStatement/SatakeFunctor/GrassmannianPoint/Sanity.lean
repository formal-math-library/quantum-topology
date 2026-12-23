import Canon.LanglandsStatement.SatakeFunctor.GrassmannianPoint
import Canon.Lemmas.LanglandsStatement.GrassmannianPoint.Affine
import Canon.Lemmas.LanglandsStatement.GrassmannianPoint.Curve
import Canon.Lemmas.LanglandsStatement.GrassmannianPoint.Factorisation
import Canon.Lemmas.LanglandsStatement.GrassmannianPoint.Line
import Canon.Lemmas.LanglandsStatement.GrassmannianPoint.Order

/-!
# Tests for the Beilinson–Drinfeld Grassmannian on discs

* On a smooth projective curve the points are the tuples with a bundle on the whole curve that is
  trivialised off the graphs; over a rational point of the curve they are the affine Grassmannian.
* Factorisation: over points with disjoint graphs a point is a family of points over these, over
  equal points it is a point over one of them.
* For a connected reductive group there is exactly one dominant relative position; in a coordinate
  of the disc it is a double coset of the loop group, for the multiplicative group an order.
* Example: the multiplicative group on the projective line.
-/

noncomputable section

namespace LanglandsStatement.GrassmannianPointTests

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry ClassicalLanglands
  HopfAlgebra GrassmannianPoint
open AlgebraicGeometry.BeilinsonDrinfeld (coord)
open AlgebraicGeometry.TrivialisedTorsor (ofSection)
open LanglandsTheory (testPointsEquiv loopTranslation)
open scoped MonObj PowerSeries LaurentSeries LaurentPolynomial

section Points

variable {k H : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FinitePresentation k H] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom]

/-- **The notion of the source.**  On a smooth projective curve a point is the same as a tuple and a
bundle on the whole curve that is trivialised off the graphs, by restriction to the disc around the
tuple. -/
theorem exists_equiv_curve {I : Type} [Fintype I] :
    ∃ Φ : ∀ R : CommAlgCat.{u} k, BeilinsonDrinfeld.Point X (hopfGroup k H) (ULift.{u} I)
        (testScheme R) ≃ GrassmannianPoint X (hopfGroup k H) I R,
      (∀ R A, ∃ j w, Φ R A = ⟨coord A.x ∘ ULift.up,
        A.cls.pullback (tupleDiscToCurve (coord A.x)) j w⟩) ∧
      ∀ (R S : CommAlgCat.{u} k) (f : R ⟶ S) A, Φ S (A.map (testHom f)) = (Φ R A).map f :=
  ⟨fun _ => Equiv.ofBijective _ ofCurve_bijective,
    fun _ A => ⟨_, (isPullback_toOffGraphs A.x).w, rfl⟩, fun _ _ f A => ofCurve_map f A⟩

/-- Over the constant tuple at a rational point of the curve the points are those of the affine
Grassmannian, compatibly with maps of algebras. -/
theorem exists_equiv_affineGrassmannian {G : Over (Spec (CommRingCat.of k))} [GrpObj G]
    {I : Type} [Unique I] (x : 𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ X) :
    ∃ Φ : ∀ R : CommAlgCat.{u} k, {A : GrassmannianPoint X G I R // ∀ i, A.points i =
        toUnit _ ≫ x} ≃ (torsorGrassmannian G).obj R,
      ∀ (R S : CommAlgCat.{u} k) (f : R ⟶ S) A B, B.1 = A.1.map f →
        Φ S B = (torsorGrassmannian G).map f (Φ R A) :=
  exists_equiv_torsorGrassmannian x

omit [IsAlgClosed k] in
/-- **Factorisation.**  Over points with disjoint graphs a point is a family of points over these,
its restrictions to the discs around them. -/
theorem exists_equiv_factors {I : Type} [Finite I] {R : CommAlgCat.{u} k}
    (x : I → (testScheme R ⟶ X))
    (hx : ∀ i j, i ≠ j → LiesOffGraphs (fun _ : PUnit.{1} => (x i).left) (𝟙 _) (x j).left) :
    ∃ Ψ : {A : GrassmannianPoint X (hopfGroup k H) I R // A.points = x} ≃
        ∀ i, {B : GrassmannianPoint X (hopfGroup k H) Unit R // B.points = fun _ => x i},
      ∀ A i, ∃ (d : tupleDisc A.1.points ∅ ⟶ tupleDisc (Ψ A i).1.points ∅)
        (d' : tupleDisc A.1.points Set.univ ⟶ tupleDisc (Ψ A i).1.points Set.univ) (w : _),
        d.map = 𝟙 R ∧ d'.map = 𝟙 R ∧ (Ψ A i).1.bundle =
          A.1.bundle.pullback (functionsTestHom X d) (functionsTestHom X d') w :=
  exists_equiv_parts rfl hx

omit [IsAlgClosed k] in
/-- Over a tuple of equal points the points are those over one of them, on the same disc. -/
theorem exists_equiv_diagonal {I : Type} [Finite I] [Nonempty I] {R : CommAlgCat.{u} k}
    (x : testScheme R ⟶ X) :
    ∃ Ψ : {A : GrassmannianPoint X (hopfGroup k H) I R // A.points = fun _ => x} ≃
        {B : GrassmannianPoint X (hopfGroup k H) Unit R // B.points = fun _ => x},
      ∀ A, ∃ (d : tupleDisc A.1.points ∅ ⟶ tupleDisc (Ψ A).1.points ∅)
        (d' : tupleDisc A.1.points Set.univ ⟶ tupleDisc (Ψ A).1.points Set.univ) (w : _),
        d.map = 𝟙 R ∧ d'.map = 𝟙 R ∧ (Ψ A).1.bundle =
          A.1.bundle.pullback (functionsTestHom X d) (functionsTestHom X d') w := by
  obtain ⟨Ψ, hΨ⟩ := exists_equiv_parts (X := X) (G := hopfGroup k H) (I := I) (α := Unit)
    (x := fun _ => x) (y := fun _ => x) (Set.range_const.trans Set.range_const.symm)
    fun a b h => absurd (Subsingleton.elim a b) h
  exact ⟨Ψ.trans (Equiv.piUnique _), fun A => hΨ A ()⟩

/-- Every tuple of points carries a point, that of the trivial bundle. -/
theorem exists_points_eq {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
    [Algebra.FinitePresentation k H] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
    {I : Type} [Finite I] {R : CommAlgCat.{u} k} (x : I → (testScheme R ⟶ X)) :
    ∃ A : GrassmannianPoint X (hopfGroup k H) I R, A.points = x :=
  ⟨⟨x, TrivialisedTorsor.Class.unit _ _⟩, rfl⟩

end Points

section Position

variable {k H : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FinitePresentation k H] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {I : Type} [Unique I] {R : CommAlgCat.{u} k}
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  (P : HopfAlgebra.BorelTorus k H Λ) {K : Type u} [Field K] [IsAlgClosed K] [Algebra k K]

/-- **Exactly one dominant cocharacter is the relative position** at a geometric point, for a
connected reductive group. -/
theorem existsUnique_dominant_position [CharZero k] [ConnectedSpace (PrimeSpectrum H)]
    (hH : IsReductive k H) (A : GrassmannianPoint X (hopfGroup k H) I R)
    (f : R ⟶ CommAlgCat.of k K) : ∃! l : Λ →+ ℤ, P.IsDominant l ∧ A.HasPosition f P l :=
  existsUnique_hasPosition P hH A f

/-- **The relative position is a double coset of loops**: in a coordinate of the disc the trivial
bundle with the trivialisation by `c` has position `l` exactly if `c⁻¹` is `t^l` between two
arcs. -/
theorem exists_coordinate_hasPosition_iff (x : I → (testScheme (CommAlgCat.of k K) ⟶ X)) :
    ∃ (φ : (PuncturedDiscData.functionsFunctor.obj (tupleDisc x ∅) : Type u) ≃ₐ[k] K⟦X⟧)
      (ψ : (PuncturedDiscData.functionsFunctor.obj (tupleDisc x Set.univ) : Type u) ≃ₐ[k] K⸨X⸩),
      (∀ r, ψ ((tupleRestriction x).hom r) = (φ r : K⸨X⸩)) ∧
      ∀ (c : tupleDiscScheme x Set.univ ⟶ hopfGroup k H) (l : Λ →+ ℤ),
        HasPosition ⟨x, (ofSection (tuplePuncture x) c).toClass⟩ (𝟙 _) P l ↔
          ∃ a b : ArcGroup k H K, (testPointsEquiv ψ c)⁻¹ = ArcGroup.toLoopGroup k H K a *
            loopTranslation P l K * ArcGroup.toLoopGroup k H K b := by
  obtain ⟨φ, ψ, h⟩ := exists_series x
  refine ⟨φ, ψ, h _ rfl, fun c l => ?_⟩
  let A : GrassmannianPoint X (hopfGroup k H) I (CommAlgCat.of k K) :=
    ⟨x, (ofSection (tuplePuncture x) c).toClass⟩
  exact hasPosition_iff_doubleCoset (A := A) P A.map_id (h _ rfl) rfl l

omit [Algebra.FinitePresentation k H] in
/-- The position of an inverse image is that at the composite geometric point. -/
theorem hasPosition_map_iff {S : CommAlgCat.{u} k} (A : GrassmannianPoint X (hopfGroup k H) I R)
    (g : R ⟶ S) (f : S ⟶ CommAlgCat.of k K) (l : Λ →+ ℤ) :
    (A.map g).HasPosition f P l ↔ A.HasPosition (g ≫ f) P l := by
  rw [HasPosition, HasPosition, map_map]

/-- Moving the trivialisation by a point of the group on the disc does not change the position. -/
theorem hasPosition_moved (x : I → (testScheme R ⟶ X))
    (c : tupleDiscScheme x Set.univ ⟶ hopfGroup k H) (a : tupleDiscScheme x ∅ ⟶ hopfGroup k H)
    (f : R ⟶ CommAlgCat.of k K) (l : Λ →+ ℤ)
    (h : HasPosition ⟨x, (ofSection (tuplePuncture x) c).toClass⟩ f P l) :
    HasPosition ⟨x, (ofSection (tuplePuncture x) (c * (tuplePuncture x ≫ a))).toClass⟩ f P l :=
  hasPosition_mul P a h

/-- Cocharacters that a rational point of the group conjugates are positions of the same points. -/
theorem hasPosition_conj {A : GrassmannianPoint X (hopfGroup k H) I R} {f : R ⟶ CommAlgCat.of k K}
    {l m : Λ →+ ℤ} (g : 𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ hopfGroup k H)
    (hg : ∀ (S : CommAlgCat.{u} k) (v : (S : Type u)ˣ), cocharacterPoint P m v =
      (toUnit _ ≫ g) * cocharacterPoint P l v * (toUnit _ ≫ g)⁻¹) (h : A.HasPosition f P l) :
    A.HasPosition f P m := by
  have h₀ := h
  obtain ⟨E, s, -, -, -, hE, hs, -⟩ := h₀
  obtain ⟨c, hc⟩ := exists_toClass_eq_ofSection E hs
  obtain ⟨ϖ, v, hϖ, hv, a, b, hab⟩ := (hasPosition_iff_of_eq P rfl (hE.symm.trans hc) l).1 h
  refine (hasPosition_iff_of_eq P rfl (hE.symm.trans hc) m).2
    ⟨ϖ, v, hϖ, hv, a * (toUnit _ ≫ g)⁻¹, (toUnit _ ≫ g) * b, ?_⟩
  have hu : tuplePuncture (A.map f).points ≫ toUnit _ ≫ g = toUnit _ ≫ g := by
    rw [← Category.assoc, toUnit_unique (tuplePuncture (A.map f).points ≫ toUnit _) (toUnit _)]
  rw [hab, hg, MonObj.comp_mul, MonObj.comp_mul, GrpObj.comp_inv, hu]
  group

/-- The trivial bundle with its own trivialisation has position zero. -/
theorem hasPosition_trivial (A : GrassmannianPoint X (hopfGroup k H) I R)
    (hA : A.bundle = TrivialisedTorsor.Class.unit _ _) (f : R ⟶ CommAlgCat.of k K) :
    A.HasPosition f P 0 :=
  hasPosition_zero P hA

/-- The position does not change when the field is extended. -/
theorem hasPosition_extension {A : GrassmannianPoint X (hopfGroup k H) I R}
    {f : R ⟶ CommAlgCat.of k K} {l : Λ →+ ℤ} (h : A.HasPosition f P l) {K' : Type u} [Field K']
    [IsAlgClosed K'] [Algebra k K'] (j : CommAlgCat.of k K ⟶ CommAlgCat.of k K') :
    A.HasPosition (f ≫ j) P l :=
  h.extension P j

end Position

section MultiplicativeGroup

open ClassicalLanglands.MultiplicativeGroup

variable {k : Type} [Field k] [IsAlgClosed k]

/-- For the multiplicative group the cocharacter `l` at `v` reads the character `n` as
`v ^ (l n)`. -/
theorem cocharacterPoint_single {R : CommAlgCat.{0} k} (l : ℤ →+ ℤ) (v : (R : Type)ˣ)
    (φ : k[T;T⁻¹] →ₐ[k] R) (h : ∀ n, φ (.T n) = ((v ^ l n : (R : Type)ˣ) : R)) :
    cocharacterPoint (borelTorus k) l v =
      testHom (CommAlgCat.ofHom φ : CommAlgCat.of k k[T;T⁻¹] ⟶ R) := by
  refine congrArg testHom (CommAlgCat.hom_ext ?_)
  refine AddMonoidAlgebra.algHom_ext (fun n => ?_) ?_
  swap
  · ext
  refine Eq.trans ?_ (h n).symm
  change AddMonoidAlgebra.lift k R ℤ _
    (AddMonoidAlgebra.mapDomain l (AddMonoidAlgebra.single n 1)) = _
  rw [AddMonoidAlgebra.mapDomain_single, AddMonoidAlgebra.lift_single]
  simp

variable {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom] {I : Type} [Unique I]
  {K : Type} [Field K] [IsAlgClosed K] [Algebra k K]

/-- For the multiplicative group the position is the order of a pole: in a coordinate of the disc
the trivial bundle whose trivialisation is the function `c` has position `l` exactly if `c` has
order `-l(1)`. -/
theorem exists_coordinate_hasPosition_gm_iff (x : I → (testScheme (CommAlgCat.of k K) ⟶ X)) :
    ∃ (φ : (PuncturedDiscData.functionsFunctor.obj (tupleDisc x ∅) : Type) ≃ₐ[k] K⟦X⟧)
      (ψ : (PuncturedDiscData.functionsFunctor.obj (tupleDisc x Set.univ) : Type) ≃ₐ[k] K⸨X⸩),
      (∀ r, ψ ((tupleRestriction x).hom r) = (φ r : K⸨X⸩)) ∧
      ∀ (c : tupleDiscScheme x Set.univ ⟶ hopfGroup k k[T;T⁻¹]) (l : ℤ →+ ℤ),
        HasPosition ⟨x, (ofSection (tuplePuncture x) c).toClass⟩ (𝟙 _) (borelTorus k) l ↔
          (ψ (algHomEquivSpec.symm c (.T 1))).order = -l 1 := by
  obtain ⟨φ, ψ, h, hψ⟩ := exists_coordinate_hasPosition_iff (borelTorus k) x
  refine ⟨φ, ψ, h, fun c l => (hψ c l).trans ((exists_doubleCoset_iff_order _ l).trans ?_)⟩
  rw [map_inv, LaurentSeries.order_units_inv, neg_eq_iff_eq_neg]
  rfl

/-- For the multiplicative group a point has at most one position. -/
theorem hasPosition_unique_gm {R : CommAlgCat.{0} k}
    {A : GrassmannianPoint X (hopfGroup k k[T;T⁻¹]) I R} {f : R ⟶ CommAlgCat.of k K} {l m : ℤ →+ ℤ}
    (hl : A.HasPosition f (borelTorus k) l) (hm : A.HasPosition f (borelTorus k) m) : l = m :=
  hasPosition_unique hl hm

/-- At every point of a curve the multiplicative group has for every integer a point of the
Grassmannian with exactly that position. -/
theorem exists_points_gm (x : I → (testScheme (CommAlgCat.of k K) ⟶ X)) :
    ∃ A : (ℤ →+ ℤ) → GrassmannianPoint X (hopfGroup k k[T;T⁻¹]) I (CommAlgCat.of k K),
      ∀ l, (A l).points = x ∧ ∀ m, (A l).HasPosition (𝟙 _) (borelTorus k) m ↔ m = l := by
  choose A hx hA using exists_hasPosition (borelTorus k) x
  refine ⟨A, fun l => ⟨hx l, fun m => ⟨fun h => hasPosition_unique_gm h (hA l), ?_⟩⟩⟩
  rintro rfl
  exact hA m

/-- So on the projective line the Grassmannian of the multiplicative group has infinitely many
rational points over one point of the line. -/
theorem exists_injective_projectiveLine :
    ∃ (x : Unit → (testScheme (CommAlgCat.of k k) ⟶ projectiveLine k))
      (A : ℤ → GrassmannianPoint (projectiveLine k) (hopfGroup k k[T;T⁻¹]) Unit
        (CommAlgCat.of k k)), Function.Injective A ∧ ∀ n, (A n).points = x := by
  have := projectiveLine.isSmoothProjectiveCurve_hom k
  obtain ⟨x⟩ := nonempty_hom_projectiveLine k
  obtain ⟨A, hA⟩ := exists_points_gm fun _ : Unit => x
  refine ⟨fun _ => x, fun n => A (zmultiplesHom ℤ n), fun m n h => ?_, fun n => (hA _).1⟩
  have h' : A (zmultiplesHom ℤ m) = A (zmultiplesHom ℤ n) := h
  have e := ((hA (zmultiplesHom ℤ m)).2 (zmultiplesHom ℤ n)).1
    (h'.symm ▸ ((hA (zmultiplesHom ℤ n)).2 _).2 rfl)
  simpa using (DFunLike.congr_fun e 1).symm

end MultiplicativeGroup

end LanglandsStatement.GrassmannianPointTests

end
