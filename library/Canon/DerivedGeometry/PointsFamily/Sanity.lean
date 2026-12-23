import Canon.DerivedGeometry.DeRham.Sanity
import Canon.DerivedGeometry.DiscreteAlgebras.Sanity
import Canon.DerivedGeometry.PointsFamily
import Canon.DerivedGeometry.Prestack.Sanity
import Canon.DerivedGeometry.QCoh.Sanity
import Canon.Lemmas.DerivedGeometry.AnimatedDG.GroundInitial
import Canon.Lemmas.DerivedGeometry.DGExamples.OddClosedGenerator
import Canon.Lemmas.DerivedGeometry.FunctorPrestackVertices
import Canon.Lemmas.DerivedGeometry.VanishingLocus
import Canon.Lemmas.InfinityCat.MappingSimplexArrows
import Canon.Lemmas.InfinityCat.MappingSimplexArrowCell
import Mathlib.Algebra.Field.ZMod

/-!
# Checks of the dg points of a family of prestacks

* The dg points of a prestack are the maps to it from the affine schemes of semifree dg algebras;
  over a ring containing `ℚ`, the setting of the source, they are equivalent to all its points,
  naturally in the prestack.  Those of the affine line over the ground algebra are the elements of
  `k`, and a map of the line that a polynomial gives takes an element to its value there.
* A prestack has a dg point with algebra `R` exactly when it has a point over the animated
  algebra of `R`; maps of prestacks keep the algebra.
* The points of the de Rham prestack over `A` are the points over the reduced quotient of `A`.
  The closed locus `c = 0` becomes its formal neighbourhood, where `c` is nilpotent, and the
  affine line over the field with two elements keeps two of its four points over the dual
  numbers.  Every prestack maps to its de Rham prestack.
* The simplices of the family over an object are the dg points of its value, and the edges over
  an arrow `f : a ⟶ b` are the edges of dg points at `a`, with the source carried along `f`.
  Modules over the family are modules at the dg points of each value, joined along the arrows;
  over one arrow the family is the mapping cylinder.
* Over a constant family of points every algebra is the algebra of exactly one vertex at each
  object, and over `ℚ` two vertices have different algebras.
-/

namespace DerivedGeometry.PointsFamilySanity

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet
  DerivedGeometry.Prestack

noncomputable section

variable {k : Type u} [CommRing k]

/-! ### Dg points as a functor -/

/-- A map of prestacks keeps the algebra of a dg point. -/
theorem dgPointsFunctor_map_algebra {X Y : Prestack k} (f : X ⟶ Y) :
    (dgPointsFunctor k).map f ≫ dgPoints.algebra Y = dgPoints.algebra X :=
  dgPointsMap_algebra f

/-- A map of prestacks sends the point and keeps the algebra. -/
theorem dgPointsFunctor_map_apply {X Y : Prestack k} (f : X ⟶ Y) {d : SimplexCategoryᵒᵖ}
    (x : ((dgPointsFunctor k).obj X).obj d) :
    (((dgPointsFunctor k).map f).app d x).1 = ((Hom.points f).app d x.1.1, x.1.2) :=
  rfl

/-- There is a dg point with algebra `R` exactly when there is a point over its animated algebra. -/
theorem exists_dgPoint_iff (Y : Prestack k) (R : (DGAlgebra k) _⦋0⦌) :
    (∃ x : ((dgPointsFunctor k).obj Y) _⦋0⦌, (dgPoints.algebra Y).app _ x = R) ↔
      ∃ p : Y.points _⦋0⦌, Y.proj.app _ p = (toAnimated k).app _ R := by
  refine ⟨?_, fun ⟨p, hp⟩ => ⟨⟨(p, R), hp⟩, rfl⟩⟩
  rintro ⟨x, rfl⟩
  exact ⟨x.1.1, x.2⟩

/-- A prestack without points has no dg points. -/
theorem exists_isEmpty_dgPointsFunctor :
    ∃ Y : Prestack k, IsEmpty (((dgPointsFunctor k).obj Y) _⦋0⦌) := by
  obtain ⟨Y, hY⟩ := QCohSanity.exists_empty (k := k)
  exact ⟨Y, ⟨fun x => (hY 0).false x.1.1⟩⟩

/-- The point has a dg point over every algebra. -/
theorem nonempty_dgPointsFunctor_point (R : (DGAlgebra k) _⦋0⦌) :
    ∃ x : ((dgPointsFunctor k).obj (point k)) _⦋0⦌, (dgPoints.algebra (point k)).app _ x = R :=
  (exists_dgPoint_iff (point k) R).2 ⟨(toAnimated k).app _ R, rfl⟩

/-- A dg point of `Y` with algebra `R` is a map from the affine scheme of `R` to `Y`: it is the
image of the identity point under such a map, which is unique up to equivalence. -/
theorem exists_hom_spec_of_dgPoint (Y : Prestack k) (x : ((dgPointsFunctor k).obj Y) _⦋0⦌) :
    ∃ f : Spec ((toAnimated k).app _ ((dgPoints.algebra Y).app _ x)) ⟶ Y,
      ((dgPointsFunctor k).map f).app _ (Spec.dgIdentityPoint _) = x ∧
        ∀ g : Spec ((toAnimated k).app _ ((dgPoints.algebra Y).app _ x)) ⟶ Y,
          ((dgPointsFunctor k).map g).app _ (Spec.dgIdentityPoint _) = x →
            InfinityCat.AreNaturallyEquivalent (Hom.points f) (Hom.points g) := by
  obtain ⟨f, hf⟩ := PrestackSanity.exists_hom_spec Y x.1.1 x.2
  exact ⟨f, Subtype.ext (Prod.ext hf rfl), fun g hg =>
    PrestackSanity.areNaturallyEquivalent_hom_spec f g
      (hf.trans (congrArg (fun z => z.1.1) hg).symm)⟩

/-- In the setting of the source, where `k` contains `ℚ`, the affine schemes of semifree dg algebras
are all affine schemes: the dg points of `Y` are equivalent to its points over all animated
algebras, naturally in `Y`. -/
theorem exists_isEquivalence_points [Algebra ℚ k] :
    ∃ η : dgPointsFunctor k ⟶ ObjectProperty.ι _ ⋙ Over.forget (animatedAlgebras k : SSet.{u + 1}),
      ∀ Y : Prestack k, InfinityCat.IsEquivalence (η.app Y) :=
  ⟨{ app := fun Y => (dgPoints Y).ι ≫ fst _ _
     naturality := fun _ _ _ => rfl }, QCohSanity.isEquivalence_dgPoints_fst⟩

/-- A polynomial, as a map of the affine line to itself. -/
def polynomialMap (p : Polynomial k) :
    forget (CommAlgCat.{u} k) ⟶ forget (CommAlgCat.{u} k) where
  app A := ↾fun x : A => Polynomial.aeval x p
  naturality _ _ f := by
    ext x
    exact Polynomial.aeval_algHom_apply f.hom x p

/-- The dg points of the affine line over the ground algebra are the elements of `k`, and the map of
the line that a polynomial `p` gives takes `a` to `p(a)`. -/
theorem exists_equiv_affineLine_dgPoints [Algebra ℚ k] :
    ∃ e : k ≃ {x : ((dgPointsFunctor k).obj (functorPrestack (forget (CommAlgCat.{u} k)))) _⦋0⦌ //
        (dgPoints.algebra _).app _ x = algebraVertex (groundSemifree k)},
      ∀ (p : Polynomial k) (a : k), ((dgPointsFunctor k).map
        (functorPrestackMap (polynomialMap p))).app _ (e a).1 = (e (p.eval a)).1 := by
  let R := algebraVertex (groundSemifree k)
  let q (a : k) : (functorPrestack (forget (CommAlgCat.{u} k))).points _⦋0⦌ :=
    functorPoint _ ((toAnimated k).app _ R) (algebraMap k (piZeroObj ((toAnimated k).app _ R)) a)
  have hk := bijective_algebraMap_piZeroObj_ground k
  refine ⟨Equiv.ofBijective (fun a => ⟨⟨(q a, R), rfl⟩, rfl⟩) ⟨fun a b h => ?_, ?_⟩, fun p a => ?_⟩
  · exact hk.1 (functorPoint_injective _ (congrArg (fun z => z.1.1.1) h))
  · rintro ⟨⟨⟨x, S⟩, hx⟩, rfl : S = R⟩
    have key : ∀ A, (functorPrestack (forget (CommAlgCat.{u} k))).proj.app _ x = A →
        ∃ a : piZeroObj A, functorPoint _ A a = x := by
      rintro _ rfl
      exact exists_functorPoint_eq x
    obtain ⟨c, hc⟩ := key ((toAnimated k).app _ R) hx
    obtain ⟨a, rfl⟩ := hk.2 c
    exact ⟨a, Subtype.ext (Subtype.ext (Prod.ext hc rfl))⟩
  · refine Subtype.ext (Prod.ext ?_ rfl)
    exact (functorPrestackMap_functorPoint (polynomialMap p) _ _).trans
      (congrArg (functorPoint _ _) (Polynomial.aeval_algebraMap_apply _ a p))

/-! ### The de Rham functor -/

/-- The de Rham prestack of the point is the point. -/
theorem isIso_deRhamFunctor_point : IsIso ((deRhamFunctor k).obj (point k)).proj :=
  DeRhamSanity.isIso_deRham_point

/-- A point of the de Rham prestack keeps its algebra and is mapped as a point. -/
theorem deRhamFunctor_map_apply {X Y : Prestack k} (f : X ⟶ Y) {d : SimplexCategoryᵒᵖ}
    (x : ((deRhamFunctor k).obj X).points.obj d) :
    ((Hom.points ((deRhamFunctor k).map f)).app d x).1 = ((Hom.points f).app d x.1.1, x.1.2) :=
  DeRhamSanity.deRhamMap_apply f x

/-- Over `ℤ` a prestack without points over an algebra can get one. -/
theorem exists_deRhamFunctor_new_point :
    ∃ (Y : Prestack ℤ) (A : (animatedAlgebras ℤ) _⦋0⦌),
      IsEmpty ((InfinityCat.fibre Y.proj A : SSet.{1}) _⦋0⦌) ∧
        Nonempty ((InfinityCat.fibre ((deRhamFunctor ℤ).obj Y).proj A : SSet.{1}) _⦋0⦌) :=
  DeRhamSanity.exists_isEmpty_nonempty_deRham

/-- Every prestack has a natural map to its de Rham prestack, along the quotients by the
nilradicals. -/
theorem exists_toDeRhamFunctor (Y : Prestack k) :
    ∃ η : Y ⟶ (deRhamFunctor k).obj Y, IsToDeRham η :=
  DeRhamSanity.exists_isToDeRham Y

/-- The points over `A` of the de Rham prestack are the points over the reduced quotient of `A`. -/
theorem nonempty_deRhamFunctor_points_equiv (Y : Prestack k) (A : (animatedAlgebras k) _⦋0⦌) :
    Nonempty ((InfinityCat.fibre ((deRhamFunctor k).obj Y).proj A : SSet.{u + 1}) _⦋0⦌ ≃
      (InfinityCat.fibre Y.proj
        ((animatedAlgebras.reducedPoints k).app _ A) : SSet.{u + 1}) _⦋0⦌) :=
  ⟨((DeRhamSanity.deRhamPointsIso Y A).app _).toEquiv⟩

/-- The discrete animated algebra of an algebra, as the value of the functor. -/
theorem ofAlgebraFunctor_mk₀ (B : Type u) [CommRing B] [Algebra k B] :
    (animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌)
      (ComposableArrows.mk₀ (CommAlgCat.of k B)) = animatedAlgebras.ofAlgebra (k := k) B :=
  Subtype.ext (DiscreteAlgebrasSanity.ofAlgebraFunctor_vertex k (CommAlgCat.of k B))

/-- The components of the reduced points of an ordinary algebra are its reduced quotient. -/
theorem nonempty_piZero_reducedPoints_iso (B : Type u) [CommRing B] [Algebra k B] :
    Nonempty (piZeroObj ((animatedAlgebras.reducedPoints k).app _
      (animatedAlgebras.ofAlgebra (k := k) B)) ≅
        (CommAlgCat.nilradicalReduction k).obj (CommAlgCat.of k B)) := by
  rw [← ofAlgebraFunctor_mk₀]
  let x : ComposableArrows (CommAlgCat.{u} k) 0 := ComposableArrows.mk₀ (CommAlgCat.of k B)
  exact ⟨(DeRhamSanity.piZeroReducedPointsIso (m := op ⦋0⦌) _ ≪≫
    DeRhamSanity.reducedPiZeroDiscreteIso (m := op ⦋0⦌) x).app 0⟩

/-- An algebra with a given property lies in the locus, up to the components of the algebra. -/
theorem nonempty_fibre_algebraLocus_iff {P : CommAlgCat.{u} k → Prop}
    (hP : ∀ ⦃R S : CommAlgCat.{u} k⦄, (R ⟶ S) → P R → P S) (A : (animatedAlgebras k) _⦋0⦌) :
    Nonempty ((InfinityCat.fibre (algebraLocus P hP).proj A : SSet.{u + 1}) _⦋0⦌) ↔
      P (piZeroObj A) := by
  constructor
  · rintro ⟨x, hx⟩
    have h : x.1 = A := (InfinityCat.vertex_mem_fibre_iff _ _ x).1 hx
    have := x.2 (𝟙 _)
    rw [op_id, CategoryTheory.Functor.map_id_apply, h] at this
    exact this
  · intro h
    let x : (InfinityCat.fullSubcomplex (animatedAlgebras k)
        (algebraLocusSet P) : SSet.{u + 1}) _⦋0⦌ :=
      ⟨A, (InfinityCat.vertex_mem_fullSubcomplex_iff A).2 h⟩
    exact ⟨⟨x, (InfinityCat.vertex_mem_fibre_iff _ _ x).2 rfl⟩⟩

/-- The de Rham prestack of the closed locus where `c` vanishes is its formal neighbourhood: it
has a point over an ordinary algebra exactly if `c` is nilpotent there. -/
theorem nonempty_deRhamFunctor_vanishing_iff (c : k) (B : Type u) [CommRing B] [Algebra k B] :
    Nonempty ((InfinityCat.fibre ((deRhamFunctor k).obj (vanishingLocus c)).proj
      (animatedAlgebras.ofAlgebra (k := k) B) : SSet.{u + 1}) _⦋0⦌) ↔
        IsNilpotent (algebraMap k B c) := by
  obtain ⟨e⟩ := nonempty_deRhamFunctor_points_equiv (vanishingLocus c)
    (animatedAlgebras.ofAlgebra (k := k) B)
  obtain ⟨i⟩ := nonempty_piZero_reducedPoints_iso (k := k) B
  refine e.nonempty_congr.trans ((nonempty_fibre_algebraLocus_iff _ _).trans ?_)
  have hi : ∀ r, i.hom.hom (algebraMap k _ r) = ((CommAlgCat.toReduction k).app
      (CommAlgCat.of k B)).hom (algebraMap k B r) := fun r =>
    (i.hom.hom.commutes r).trans (AlgHom.commutes _ r).symm
  rw [← CommAlgCat.ReducedQuotientSanity.toReduction_eq_zero_iff k (CommAlgCat.of k B), ← hi]
  exact (map_eq_zero_iff _ (ConcreteCategory.bijective_of_isIso i.hom).1).symm

/-- The points over `A` of the prestack of a functor are its values on `π₀(A)`. -/
theorem nonempty_equiv_functorPrestack (F : CommAlgCat.{u} k ⥤ Type u)
    (A : (animatedAlgebras k) _⦋0⦌) :
    Nonempty (F.obj (piZeroObj A) ≃
      (InfinityCat.fibre (functorPrestack F).proj A : SSet.{u + 1}) _⦋0⦌) := by
  refine ⟨Equiv.ofBijective (fun a => ⟨functorPoint F A a,
    (InfinityCat.vertex_mem_fibre_iff _ _ _).2 rfl⟩)
      ⟨fun a b h => functorPoint_injective A (congrArg Subtype.val h), ?_⟩⟩
  rintro ⟨x, hx⟩
  obtain rfl := (InfinityCat.vertex_mem_fibre_iff _ _ _).1 hx
  obtain ⟨a, ha⟩ := exists_functorPoint_eq x
  exact ⟨a, Subtype.ext ha⟩

/-- The reduced quotient of the dual numbers over a reduced ring is that ring. -/
theorem nonempty_reduction_dualNumber_equiv [IsReduced k] :
    Nonempty ((CommAlgCat.nilradicalReduction k).obj (CommAlgCat.of k (DualNumber k)) ≃ k) := by
  have h : nilradical (DualNumber k) = RingHom.ker (TrivSqZeroExt.fstHom k k k) := by
    ext x
    refine ⟨fun hx => ((mem_nilradical.1 hx).map (TrivSqZeroExt.fstHom k k k)).eq_zero,
      fun hx => mem_nilradical.2 ⟨2, ?_⟩⟩
    have hx' : x.fst = 0 := hx
    ext <;> simp [pow_two, hx']
  exact ⟨(Ideal.quotEquivOfEq h).toEquiv.trans (Ideal.quotientKerAlgEquivOfSurjective
    (f := TrivSqZeroExt.fstHom k k k) fun r => ⟨algebraMap k _ r, rfl⟩).toEquiv⟩

/-- The affine line over the field with two elements: its de Rham prestack has two points over the
dual numbers, where the line itself has four. -/
theorem card_deRhamFunctor_affineLine :
    Nat.card ((InfinityCat.fibre ((deRhamFunctor (ZMod 2)).obj
      (functorPrestack (forget (CommAlgCat.{0} (ZMod 2))))).proj
        (animatedAlgebras.ofAlgebra (k := ZMod 2) (DualNumber (ZMod 2))) : SSet.{1}) _⦋0⦌) = 2 ∧
    Nat.card ((InfinityCat.fibre (functorPrestack (forget (CommAlgCat.{0} (ZMod 2)))).proj
        (animatedAlgebras.ofAlgebra (k := ZMod 2) (DualNumber (ZMod 2))) : SSet.{1}) _⦋0⦌) = 4 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  constructor
  · obtain ⟨e⟩ := nonempty_deRhamFunctor_points_equiv
      (functorPrestack (forget (CommAlgCat.{0} (ZMod 2))))
      (animatedAlgebras.ofAlgebra (k := ZMod 2) (DualNumber (ZMod 2)))
    obtain ⟨i⟩ := nonempty_piZero_reducedPoints_iso (k := ZMod 2) (DualNumber (ZMod 2))
    refine (Nat.card_congr (e.trans ((nonempty_equiv_functorPrestack _ _).some.symm.trans
      ((CommAlgCat.algEquivOfIso i).toEquiv.trans
        (nonempty_reduction_dualNumber_equiv (k := ZMod 2)).some)))).trans ?_
    simp
  · rw [← ofAlgebraFunctor_mk₀]
    refine (Nat.card_congr ((nonempty_equiv_functorPrestack _ _).some.symm.trans
      (CommAlgCat.algEquivOfIso (piZeroOfAlgebraIso _)).toEquiv)).trans ?_
    refine (Nat.card_prod (ZMod 2) (ZMod 2)).trans ?_
    simp

/-! ### The family -/

variable {C : Type (u + 1)} [Category.{u} C] (F : C ⥤ Prestack k)

/-- The simplices over an object are the dg points of its value. -/
theorem existsUnique_inclusion {d : SimplexCategoryᵒᵖ} (c : C) (x : (pointsFamily F).obj d)
    (hx : (InfinityCat.diagramMappingSimplex.base _).app d x = (Functor.const _).obj (op c)) :
    ∃! p : ((dgPointsFunctor k).obj (F.obj c)).obj d,
      (InfinityCat.diagramMappingSimplex.inclusion (F ⋙ dgPointsFunctor k) c).app d p = x := by
  obtain ⟨σ, p⟩ := x
  obtain rfl : σ = (Functor.const _).obj (op c) := hx
  refine ⟨p, rfl, fun q hq => ?_⟩
  exact eq_of_heq (Sigma.mk.inj hq).2

/-- A family of prestacks without points has no vertices. -/
theorem isEmpty_pointsFamily (h : ∀ (c : C) d, IsEmpty ((F.obj c).points.obj d)) :
    IsEmpty ((pointsFamily F) _⦋0⦌) :=
  ⟨fun x => (h _ _).false x.2.1.1⟩

/-- On the value at an object the algebra is that of the dg points. -/
theorem inclusion_algebra (c : C) :
    InfinityCat.diagramMappingSimplex.inclusion (F ⋙ dgPointsFunctor k) c ≫ pointsFamily.algebra F =
      dgPoints.algebra (F.obj c) :=
  rfl

/-- The value at `c` has a dg point with algebra `R` exactly when it has a point over the animated
algebra of `R`. -/
theorem exists_dgPoint_value_iff (c : C) (R : (DGAlgebra k) _⦋0⦌) :
    (∃ p : ((dgPointsFunctor k).obj (F.obj c)) _⦋0⦌,
      (InfinityCat.diagramMappingSimplex.inclusion (F ⋙ dgPointsFunctor k) c ≫
        pointsFamily.algebra F).app _ p = R) ↔
      ∃ q : (F.obj c).points _⦋0⦌, (F.obj c).proj.app _ q = (toAnimated k).app _ R := by
  refine ⟨?_, fun ⟨q, hq⟩ => ⟨⟨(q, R), hq⟩, rfl⟩⟩
  rintro ⟨p, rfl⟩
  exact ⟨p.1.1, p.2⟩

/-- The family has a vertex with algebra `R` exactly when some value has a point over the animated
algebra of `R`. -/
theorem exists_vertex_iff (R : (DGAlgebra k) _⦋0⦌) :
    (∃ x : (pointsFamily F) _⦋0⦌, (pointsFamily.algebra F).app _ x = R) ↔
      ∃ (c : C) (q : (F.obj c).points _⦋0⦌), (F.obj c).proj.app _ q = (toAnimated k).app _ R := by
  refine ⟨?_, fun ⟨c, q, hq⟩ => ⟨(InfinityCat.diagramMappingSimplex.inclusion
    (F ⋙ dgPointsFunctor k) c).app _ ⟨(q, R), hq⟩, rfl⟩⟩
  rintro ⟨x, rfl⟩
  exact ⟨_, x.2.1.1, x.2.2⟩

/-- The edges of the family over an arrow `f : a ⟶ b` are the edges of dg points of `F a`, with
the source carried to `F b`. -/
theorem exists_edges_equiv {a b : C} (f : a ⟶ b) :
    ∃ e : ((dgPointsFunctor k).obj (F.obj a)) _⦋1⦌ ≃
        {x : (pointsFamily F) _⦋1⦌ // (InfinityCat.diagramMappingSimplex.base
          (F ⋙ dgPointsFunctor k)).app _ x = ComposableArrows.mk₁ f.op},
      ∀ p, (pointsFamily F).δ 1 (e p).1 =
        (InfinityCat.diagramMappingSimplex.inclusion (F ⋙ dgPointsFunctor k) b).app _
          (((dgPointsFunctor k).map (F.map f)).app _ (((dgPointsFunctor k).obj _).δ 1 p)) := by
  refine ⟨Equiv.ofBijective (fun p => ⟨⟨ComposableArrows.mk₁ f.op, p⟩, rfl⟩)
    ⟨fun p q h => ?_, ?_⟩, fun p => Sigma.ext (ComposableArrows.ext₀ rfl) HEq.rfl⟩
  · exact eq_of_heq (Sigma.mk.inj (congrArg Subtype.val h)).2
  · rintro ⟨⟨σ, p⟩, hσ⟩
    obtain rfl : σ = ComposableArrows.mk₁ f.op := hσ
    exact ⟨p, rfl⟩

/-- An arrow between different objects joins different vertices of the family by an edge with
constant algebra. -/
theorem exists_edge_of_arrow {a b : C} (f : a ⟶ b) (hab : a ≠ b)
    (p : ((dgPointsFunctor k).obj (F.obj a)) _⦋0⦌) :
    ∃ (x y : (pointsFamily F) _⦋0⦌) (e : Edge x y), x ≠ y ∧
      (pointsFamily.algebra F).app _ e.edge =
        (DGAlgebra k).σ 0 ((pointsFamily.algebra F).app _ x) := by
  let v : (pointsFamily F) _⦋1⦌ := ⟨ComposableArrows.mk₁ f.op, ((dgPointsFunctor k).obj _).σ 0 p⟩
  have hσ : (pointsFamily.algebra F).app _ v = (DGAlgebra k).σ 0 _ :=
    SSet.σ_naturality_apply (dgPoints.algebra (F.obj a)) 0 p
  have hv : (pointsFamily.algebra F).app _ v =
      (DGAlgebra k).σ 0 ((pointsFamily.algebra F).app _ ((pointsFamily F).δ 1 v)) := by
    rw [SSet.δ_naturality_apply, hσ]
    exact congrArg _ (SSet.δ_comp_σ_succ_apply (i := 0) _).symm
  refine ⟨_, _, Edge.mk v rfl rfl, fun h => hab ?_, hv⟩
  have h' := congrArg ((InfinityCat.diagramMappingSimplex.base (F ⋙ dgPointsFunctor k)).app _) h
  exact (Opposite.op_injective (congrArg (fun c : ComposableArrows Cᵒᵖ 0 => c.obj 0) h')).symm

/-- An arrow `f : a ⟶ b` joins the dg points of `F a` to their images in `F b`, with constant
algebras. -/
theorem exists_homotopy_of_arrow {a b : C} (f : a ⟶ b) :
    ∃ H : (dgPointsFunctor k).obj (F.obj a) ⊗ Δ[1] ⟶ pointsFamily F,
      ι₀ ≫ H = (dgPointsFunctor k).map (F.map f) ≫
        InfinityCat.diagramMappingSimplex.inclusion (F ⋙ dgPointsFunctor k) b ∧
      ι₁ ≫ H = InfinityCat.diagramMappingSimplex.inclusion (F ⋙ dgPointsFunctor k) a ∧
      H ≫ pointsFamily.algebra F = fst _ _ ≫ dgPoints.algebra (F.obj a) := by
  let G := F ⋙ dgPointsFunctor k
  have h₀ := InfinityCat.diagramMappingSimplex.ι₀_arrowCell G f
  have h₁ := InfinityCat.diagramMappingSimplex.ι₁_arrowCell G f
  refine ⟨InfinityCat.diagramMappingSimplex.arrowCell G f, ?_, ?_, ?_⟩
  · exact h₀
  · exact h₁
  · ext d ⟨p, t⟩
    exact ConcreteCategory.congr_hom (NatTrans.congr_app (dgPointsMap_algebra (F.map
      ((ComposableArrows.mk₁ f.op).map (homOfLE (Fin.le_last
        ((SSet.stdSimplex.objEquiv t).toOrderHom (Fin.last _))))).unop)) d) p

/-- A family of modules over the family restricts to modules at the dg points of each value, and
along an arrow `f : a ⟶ b` the modules of `F b` pulled back to `F a` are joined to those of
`F a`. -/
theorem exists_homotopy_modules {s : pointsFamily F ⟶ moduleFamily k}
    (hs : s ≫ moduleFamilyToAlgebra k = pointsFamily.algebra F) {a b : C} (f : a ⟶ b) :
    ∃ H : (dgPointsFunctor k).obj (F.obj a) ⊗ Δ[1] ⟶ moduleFamily k,
      ι₀ ≫ H = (dgPointsFunctor k).map (F.map f) ≫
        InfinityCat.diagramMappingSimplex.inclusion (F ⋙ dgPointsFunctor k) b ≫ s ∧
      ι₁ ≫ H = InfinityCat.diagramMappingSimplex.inclusion (F ⋙ dgPointsFunctor k) a ≫ s ∧
      H ≫ moduleFamilyToAlgebra k = fst _ _ ≫ dgPoints.algebra (F.obj a) := by
  obtain ⟨H, h₀, h₁, h⟩ := exists_homotopy_of_arrow F f
  refine ⟨H ≫ s, ?_, ?_, ?_⟩
  · rw [← Category.assoc, h₀, Category.assoc]
  · rw [← Category.assoc, h₁]
  · rw [Category.assoc, hs, h]

/-- Over one arrow `f` the family is the mapping cylinder of `f` on dg points: a map out of it is
one out of the dg points of the target, with a homotopy from its pullback to the source. -/
theorem exists_isPushout_arrow {k : Type} [CommRing k] {Y Z : Prestack k} (f : Y ⟶ Z) :
    let F : InfinityCat.diagramMappingSimplex.OneArrow ⥤ Prestack k :=
      inducedFunctor _ ⋙ ComposableArrows.mk₁ f
    ∃ (i : (dgPointsFunctor k).obj Z ⟶ pointsFamily F)
      (j : (dgPointsFunctor k).obj Y ⊗ Δ[1] ⟶ pointsFamily F),
      IsPushout ((dgPointsFunctor k).map f) ι₀ i j ∧
        i ≫ pointsFamily.algebra F = dgPoints.algebra Z ∧
        j ≫ pointsFamily.algebra F = fst _ _ ≫ dgPoints.algebra Y := by
  intro F
  exact ⟨_, _, InfinityCat.diagramMappingSimplex.isPushout_arrowCell (F ⋙ dgPointsFunctor k), rfl,
    rfl⟩

/-- The algebra commutes with the faces. -/
theorem algebra_face (x : (pointsFamily F) _⦋1⦌) (i : Fin 2) :
    (pointsFamily.algebra F).app _ ((pointsFamily F).δ i x) =
      (DGAlgebra k).δ i ((pointsFamily.algebra F).app _ x) :=
  SSet.δ_naturality_apply (pointsFamily.algebra F) i x

/-- In a constant family of points every algebra is that of exactly one vertex at each object. -/
theorem existsUnique_vertex_const (c : C) (R : (DGAlgebra k) _⦋0⦌) :
    ∃! x : (pointsFamily ((Functor.const C).obj (point k))) _⦋0⦌,
      (InfinityCat.diagramMappingSimplex.base _).app _ x = (Functor.const _).obj (op c) ∧
        (pointsFamily.algebra ((Functor.const C).obj (point k))).app _ x = R := by
  obtain ⟨p, hp⟩ := nonempty_dgPointsFunctor_point R
  refine ⟨(InfinityCat.diagramMappingSimplex.inclusion _ c).app _ p, ⟨rfl, hp⟩, ?_⟩
  rintro x ⟨hc, hR⟩
  obtain ⟨q, rfl, -⟩ := existsUnique_inclusion _ c x hc
  refine congrArg _ (Subtype.ext (Prod.ext ?_ (hR.trans hp.symm)))
  exact q.2.trans ((congrArg ((toAnimated k).app _) (hR.trans hp.symm)).trans p.2.symm)

/-- The category with one object. -/
abbrev OneObject : Type 1 :=
  InducedCategory (Discrete PUnit.{1}) fun _ : PUnit.{2} => (⟨PUnit.unit⟩ : Discrete PUnit.{1})

/-- Over `ℚ` two vertices of the constant family have different algebras. -/
theorem exists_algebra_ne :
    ∃ x y : (pointsFamily ((Functor.const (InducedCategory (Discrete PUnit.{1})
        fun _ : PUnit.{2} => (⟨PUnit.unit⟩ : Discrete PUnit.{1}))).obj (point ℚ))) _⦋0⦌,
      (pointsFamily.algebra _).app _ x ≠ (pointsFamily.algebra _).app _ y := by
  obtain ⟨x, ⟨-, hx⟩, -⟩ := existsUnique_vertex_const (C := OneObject) PUnit.unit
    DGExamples.closedOddAlgebra
  obtain ⟨y, ⟨-, hy⟩, -⟩ := existsUnique_vertex_const (C := OneObject) PUnit.unit
    (groundVertex ℚ)
  refine ⟨x, y, fun h => ?_⟩
  have h' : DGExamples.closedOddAlgebra = groundVertex ℚ := hx.symm.trans (h.trans hy)
  have h'' : (⟨DGExamples.closedOddDual, DGExamples.isSemifree_closedOddDual⟩ :
      {R : CommDGAlgCat.{0} ℚ // IsSemifree R}) =
        ⟨groundAlgebra ℚ, isSemifree_groundAlgebra ℚ⟩ :=
    congrArg (fun v : (DGAlgebra ℚ) _⦋0⦌ => (show EnrichedFunctor SSet.{0}
      (SimplicialThickening (ULift.{0} (Fin 1))) (semifreeAlgebras ℚ).Obj from v).obj ⟨⟨0⟩⟩) h'
  have h1 : ∀ z ∈ DGExamples.closedOddDual.obj.deg 1, z = 0 := by
    rw [show DGExamples.closedOddDual = groundAlgebra ℚ from congrArg Subtype.val h'']
    exact fun z hz => eq_zero_of_mem_groundDeg ℚ one_ne_zero hz
  exact one_ne_zero (α := ℚ) (congrArg TrivSqZeroExt.snd (h1 _ DGExamples.oddEps_mem))

end

end DerivedGeometry.PointsFamilySanity
