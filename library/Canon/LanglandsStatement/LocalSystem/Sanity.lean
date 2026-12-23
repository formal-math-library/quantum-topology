import Canon.DerivedGeometry.PointPrestack
import Canon.DerivedGeometry.SchemePoints.Sanity
import Canon.InfinityCat.MappingFibration.Sanity
import Canon.LanglandsStatement.LocalSystem
import Canon.Lemmas.DerivedGeometry.AlgebraLocus
import Canon.Lemmas.DerivedGeometry.ReducedPiZeroDiscrete
import Canon.Lemmas.LanglandsTheory.LocalSystem.DeRhamSections
import Canon.Lemmas.LanglandsTheory.LocalSystem.UniversalProperty
import Canon.Lemmas.LanglandsStatement.LocalSystems.PointSmoothPoint
import Canon.Lemmas.LanglandsStatement.LocalSystemsP1.TrivialLocalSystem
import Mathlib.Algebra.DualNumber

/-!
# Tests of the prestack of local systems

* the de Rham prestack of the empty scheme has no points over a nonzero algebra, that of a scheme
  with a rational point has points over every algebra;
* local systems with values in the point form the point; with values in a prestack without points
  there are none, as soon as the scheme has a rational point;
* the points of `X_dR` over `A` are those of `X` over `(π₀ A)_red`, so affine `n`-space gives
  `n`-tuples in the reduced ring, and `Spec k[ε]` and the line see nothing of `ε` over `k[ε]`;
* pulling back the universal local system is a homotopy equivalence from maps `T ⟶ LS` to maps
  `T × X_dR ⟶ Z`, so maps `X_dR ⟶ Z` are points of `LS`; the trivial systems pull it back to the
  projection; on `Spec k` local systems with values in `Z`, such as `pt/G`, are `Z`;
* a local system over the point is a map `X_dR ⟶ Z`; every family is exactly such a pullback,
  unique up to homotopy;
* the value of the tautological local system at a point of `X_dR` is that point, so it separates
  the points `0` and `1` of the line, and a constant one has the same value everywhere; every point
  of `Z` over an animated algebra is a value, and each `G`-torsor gives a constant local system with
  values in `pt/G`.
-/

noncomputable section

universe u

open CategoryTheory Limits Simplicial Opposite AlgebraicGeometry DerivedGeometry

namespace LanglandsStatement.LocalSystemSanity

variable {k : Type u} [CommRing k]

/-- The reduced components of an animated algebra. -/
abbrev reducedAlgebra (A : (animatedAlgebras k) _⦋0⦌) : CommAlgCat.{u} k :=
  ((animatedAlgebras.reducedPiZero k).app _ A).obj 0

/-- A rational point gives a point of the de Rham prestack over every algebra. -/
theorem exists_point (X : Over (Spec (CommRingCat.of k))) (s : Over.mk (𝟙 _) ⟶ X)
    (A : (animatedAlgebras k) _⦋0⦌) :
    ∃ P : (schemeDeRham X).points _⦋0⦌, (schemeDeRham X).proj.app _ P = A :=
  let f : (algSpec (CommRingCat.of k)).obj (op (reducedAlgebra A)) ⟶ Over.mk (𝟙 _) :=
    Over.homMk (V := Over.mk (𝟙 (Spec (CommRingCat.of k))))
      ((algSpec (CommRingCat.of k)).obj (op (reducedAlgebra A))).hom (Category.comp_id _)
  ⟨⟨(ComposableArrows.mk₀
    (⟨reducedAlgebra A, f ≫ s⟩ : ((Scheme.schemePoints (CommRingCat.of k)).obj X).Elements), A),
    ComposableArrows.ext₀ rfl⟩, rfl⟩

/-- The empty scheme over `k`. -/
abbrev emptyScheme (k : Type u) [CommRing k] : Over (Spec (CommRingCat.of k)) :=
  Over.mk (Scheme.emptyTo (Spec (CommRingCat.of k)))

/-- The de Rham prestack of the empty scheme has points only over algebras with vanishing reduced
components. -/
theorem subsingleton_of_point_empty (P : (schemeDeRham (emptyScheme k)).points _⦋0⦌) :
    Subsingleton (reducedAlgebra ((schemeDeRham (emptyScheme k)).proj.app _ P)) := by
  have h : ∀ (e : ((Scheme.schemePoints (CommRingCat.of k)).obj (emptyScheme k)).Elements)
      (R : CommAlgCat.{u} k), e.1 = R → Subsingleton R := by
    rintro ⟨R, f⟩ _ rfl
    refine not_nontrivial_iff_subsingleton.1 fun _ => ?_
    exact (IsEmpty.false (α := (∅ : Scheme.{u})) ((CommaMorphism.left f) (Classical.arbitrary
      (PrimeSpectrum R))))
  exact h (P.1.1.obj 0) _
    (congrArg (fun s : ComposableArrows (CommAlgCat.{u} k) 0 => s.obj 0) P.2)

/-- The de Rham prestack of the empty scheme has no point over a nonzero discrete algebra. -/
theorem not_exists_point_empty (R : CommAlgCat.{u} k) [Nontrivial R] :
    ¬ ∃ P : (schemeDeRham (emptyScheme k)).points _⦋0⦌,
      (schemeDeRham (emptyScheme k)).proj.app _ P =
        (animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌) (ComposableArrows.mk₀ R) := by
  rintro ⟨P, hP⟩
  have h := subsingleton_of_point_empty P
  rw [hP] at h
  have := nontrivial_reducedPiZero_discrete R
  exact not_subsingleton _ h

/-- Local systems with values in the point form the point. -/
theorem isIso_of_point (X : Over (Spec (CommRingCat.of k))) :
    IsIso (localSystems X (Prestack.point k)).proj := by
  have key : ∀ {U : Over (animatedAlgebras k)} (a b : U ⟶ (Prestack.point k).obj), a = b :=
    fun a b => Over.OverMorphism.ext
      ((Category.comp_id a.left).symm.trans ((Over.w a).trans ((Over.w b).symm.trans
        (Category.comp_id b.left))))
  have : ∀ n, IsIso ((localSystems X (Prestack.point k)).proj.app n) := fun n =>
    (isIso_iff_bijective _).2 ⟨fun (x : InfinityCat.MappingSimplex _ _ n)
        (y : InfinityCat.MappingSimplex _ _ n) (h : SSet.yonedaEquiv x.base = SSet.yonedaEquiv y.base) =>
      InfinityCat.MappingSimplex.eq_of_map_eq (SSet.yonedaEquiv.injective h) (key _ _),
      fun σ => ⟨InfinityCat.MappingSimplex.mk (SSet.yonedaEquiv.symm σ)
        (Over.homMk ((InfinityCat.arrowsOut _).obj _).hom (Category.comp_id _)),
        Equiv.apply_symm_apply _ _⟩⟩
  exact NatIso.isIso_of_isIso_app _

/-- With values in a prestack without points there are no local systems on a scheme with a
rational point. -/
theorem isEmpty_of_isEmpty (X : Over (Spec (CommRingCat.of k))) (s : Over.mk (𝟙 _) ⟶ X)
    (Z : Prestack k) (hZ : IsEmpty (Z.points _⦋0⦌)) :
    IsEmpty ((localSystems X Z).points _⦋0⦌) := by
  refine ⟨fun x => ?_⟩
  obtain ⟨P, hP⟩ := exists_point X s ((localSystems X Z).proj.app _ x)
  refine hZ.false ?_
  exact (universalLocalSystem X Z).left.app _
    (SSet.yonedaEquiv (pullback.lift (SSet.yonedaEquiv.symm x) (SSet.yonedaEquiv.symm P)
      (SSet.yonedaEquiv.injective (by
        rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply,
          Equiv.apply_symm_apply]
        exact hP.symm))))

/-- The universal local system lies over the algebras of the points of `X_dR`. -/
theorem universalLocalSystem_proj (X : Over (Spec (CommRingCat.of k))) (Z : Prestack k) :
    (universalLocalSystem X Z).left ≫ Z.proj =
      pullback.snd (localSystems X Z).obj.hom (schemeDeRham X).obj.hom ≫
        (schemeDeRham X).obj.hom :=
  Over.w (universalLocalSystem X Z)

/-! ## Points of the de Rham prestack -/

/-- The points over `A` are the points of `X` over `(π₀ A)_red`. -/
def pointsEquiv (X : Over (Spec (CommRingCat.of k))) (A : (animatedAlgebras k) _⦋0⦌) :
    {P : (schemeDeRham X).points _⦋0⦌ // (schemeDeRham X).proj.app _ P = A} ≃
      ((Scheme.schemePoints (CommRingCat.of k)).obj X).obj (reducedAlgebra A) where
  toFun P :=
    cast (congrArg ((Scheme.schemePoints (CommRingCat.of k)).obj X).obj
      ((congrArg (fun s : ComposableArrows (CommAlgCat.{u} k) 0 => s.obj 0) P.1.2).trans
        (congrArg reducedAlgebra P.2))) (P.1.1.1.obj 0).2
  invFun f := ⟨⟨(ComposableArrows.mk₀
    (⟨reducedAlgebra A, f⟩ : ((Scheme.schemePoints (CommRingCat.of k)).obj X).Elements), A),
    ComposableArrows.ext₀ rfl⟩, rfl⟩
  left_inv := by
    rintro ⟨⟨⟨c, a⟩, hc⟩, ha⟩
    obtain rfl : a = A := ha
    refine Subtype.ext (Subtype.ext (Prod.ext (ComposableArrows.ext₀ ?_) rfl))
    exact Sigma.ext
      (congrArg (fun s : ComposableArrows (CommAlgCat.{u} k) 0 => s.obj 0) hc).symm
      (cast_heq _ _)
  right_inv _ := rfl

/-- The reduced components of the discrete animated algebra of `R` are `R ⧸ nilradical R`. -/
def reducedDiscreteIso (R : CommAlgCat.{u} k) :
    reducedAlgebra ((animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌) (ComposableArrows.mk₀ R)) ≅
      (CommAlgCat.nilradicalReduction k).obj R :=
  (CommAlgCat.nilradicalReduction k).mapIso (piZeroOfAlgebraIso R)

/-- Value: the points of the de Rham prestack of `Spec B` over the discrete algebra of `R` are the
algebra maps from `B` to `R ⧸ nilradical R`. -/
def pointsAffineEquiv (B R : CommAlgCat.{u} k) :
    {P : (schemeDeRham ((algSpec (CommRingCat.of k)).obj (op B))).points _⦋0⦌ //
      (schemeDeRham ((algSpec (CommRingCat.of k)).obj (op B))).proj.app _ P =
        (animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌) (ComposableArrows.mk₀ R)} ≃
      (B →ₐ[k] (R ⧸ nilradical (R : Type u))) :=
  (pointsEquiv _ _).trans (((Scheme.SchemePointsSanity.pointsSpecEquiv _ _ _).symm.trans
    (reducedDiscreteIso R).homToEquiv).trans
      ⟨fun φ => φ.hom, CommAlgCat.ofHom, fun _ => rfl, fun _ => rfl⟩)

/-- Value: the de Rham prestack of affine `n`-space has as points over `R` the `n`-tuples of
`R ⧸ nilradical R`. -/
theorem nonempty_points_affineSpace (n : ℕ) (R : CommAlgCat.{u} k) :
    Nonempty ({P : (schemeDeRham ((algSpec (CommRingCat.of k)).obj
        (op (CommAlgCat.of k (MvPolynomial (Fin n) k))))).points _⦋0⦌ //
      (schemeDeRham ((algSpec (CommRingCat.of k)).obj
        (op (CommAlgCat.of k (MvPolynomial (Fin n) k))))).proj.app _ P =
          (animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌) (ComposableArrows.mk₀ R)} ≃
      (Fin n → R ⧸ nilradical (R : Type u))) :=
  ⟨(pointsAffineEquiv _ R).trans
    { toFun := fun φ i => φ (MvPolynomial.X i)
      invFun := fun v => MvPolynomial.aeval v
      left_inv := fun φ => (MvPolynomial.aeval_unique φ).symm
      right_inv := fun v => funext fun i => MvPolynomial.aeval_X v i }⟩

/-- Over a reduced `k` the algebra `k[ε]` reduces to `k`. -/
theorem nonempty_reduction_dualNumber [IsReduced k] :
    Nonempty ((DualNumber k ⧸ nilradical (DualNumber k)) ≃ₐ[k] k) := by
  have h : nilradical (DualNumber k) = RingHom.ker (TrivSqZeroExt.fstHom k k k) := by
    ext x
    rw [mem_nilradical, RingHom.mem_ker]
    constructor
    · exact fun hx => (hx.map (TrivSqZeroExt.fstHom k k k)).eq_zero
    · exact fun hx => ⟨2, by
        ext <;> simp [pow_two, show x.fst = 0 from hx]⟩
  exact ⟨(Ideal.quotientEquivAlgOfEq k h).trans
    (Ideal.quotientKerAlgEquivOfSurjective
      (f := TrivSqZeroExt.fstHom k k k) TrivSqZeroExt.fst_surjective)⟩

/-- Value: over the non-reduced `k[ε]` the de Rham prestack of the line has the points of the line
over `k`, one for each element of `k`, not those over `k[ε]`. -/
theorem nonempty_points_line_dualNumber [IsReduced k] :
    Nonempty ({P : (schemeDeRham ((algSpec (CommRingCat.of k)).obj
        (op (CommAlgCat.of k (MvPolynomial (Fin 1) k))))).points _⦋0⦌ //
      (schemeDeRham ((algSpec (CommRingCat.of k)).obj
        (op (CommAlgCat.of k (MvPolynomial (Fin 1) k))))).proj.app _ P =
          (animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌)
            (ComposableArrows.mk₀ (CommAlgCat.of k (DualNumber k)))} ≃ k) :=
  let ⟨e⟩ := nonempty_points_affineSpace 1 (CommAlgCat.of k (DualNumber k))
  let ⟨r⟩ := nonempty_reduction_dualNumber (k := k)
  ⟨e.trans ((Equiv.funUnique _ _).trans r.toEquiv)⟩

/-- Value: for a reduced `k` the de Rham prestack of `Spec k[ε]` has one point over `k[ε]`,
the reduction, where `Spec k[ε]` itself has one for each `ε ↦ c ε`. -/
theorem subsingleton_points_dualNumber [IsReduced k] :
    Subsingleton {P : (schemeDeRham ((algSpec (CommRingCat.of k)).obj
        (op (CommAlgCat.of k (DualNumber k))))).points _⦋0⦌ //
      (schemeDeRham ((algSpec (CommRingCat.of k)).obj
        (op (CommAlgCat.of k (DualNumber k))))).proj.app _ P =
          (animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌)
            (ComposableArrows.mk₀ (CommAlgCat.of k (DualNumber k)))} := by
  obtain ⟨r⟩ := nonempty_reduction_dualNumber (k := k)
  have : Subsingleton (DualNumber k →ₐ[k] k) := ⟨fun f g => DualNumber.algHom_ext (by
    have h : IsNilpotent (DualNumber.eps : DualNumber k) := ⟨2, by simp [pow_two]⟩
    rw [(h.map f).eq_zero, (h.map g).eq_zero])⟩
  have : Subsingleton (DualNumber k →ₐ[k] (DualNumber k ⧸ nilradical (DualNumber k))) :=
    (AlgEquiv.arrowCongr AlgEquiv.refl r).subsingleton
  exact (pointsAffineEquiv _ _).subsingleton

/-! ## The universal local system -/

/-- `f × 1 : T × X_dR ⟶ LS × X_dR` of a map `f : T ⟶ LS`. -/
abbrev timesDeRham {X : Over (Spec (CommRingCat.of k))} {Z T : Prestack k}
    (f : T.obj ⟶ (localSystems X Z).obj) :
    Over.mk (pullback.snd T.obj.hom (schemeDeRham X).obj.hom ≫ (schemeDeRham X).obj.hom) ⟶
      Over.mk (pullback.snd (localSystems X Z).obj.hom (schemeDeRham X).obj.hom ≫
        (schemeDeRham X).obj.hom) :=
  Over.homMk (pullback.lift (pullback.fst _ _ ≫ f.left) (pullback.snd _ _)
      (by rw [Category.assoc, Over.w f, pullback.condition]))
    (pullback.lift_snd_assoc _ _ _ _)

/-- Universal property: pulling back the universal local system is a homotopy equivalence from the
space of maps `T ⟶ LS` to the space of maps `T × X_dR ⟶ Z`. -/
theorem exists_pullback_equivalence (X : Over (Spec (CommRingCat.of k))) (Z T : Prestack k) :
    ∃ Φ : SSet.overSHom T.obj (localSystems X Z).obj ⟶ SSet.overSHom
        (Over.mk (pullback.snd T.obj.hom (schemeDeRham X).obj.hom ≫ (schemeDeRham X).obj.hom))
        Z.obj,
      InfinityCat.IsHomotopyEquivalence Φ ∧ ∀ f : T.obj ⟶ (localSystems X Z).obj,
        Φ.app (op ⦋0⦌) ((SSet.overSHomEquiv _ _ f).app _ PUnit.unit) =
          (SSet.overSHomEquiv _ _ (timesDeRham f ≫ universalLocalSystem X Z)).app _ PUnit.unit :=
  ⟨InfinityCat.mappingFibration.uncurryMap T.obj (schemeDeRham X).obj Z.obj,
    InfinityCat.mappingFibration.isHomotopyEquivalence_uncurryMap T.property Z.property,
    fun f => InfinityCat.mappingFibration.Sanity.uncurryMap_vertex f⟩

/-- A map `X_dR ⟶ Z` is a local system: a point of `LS`. -/
theorem nonempty_point_of_map (X : Over (Spec (CommRingCat.of k))) (Z : Prestack k)
    (c : schemeDeRham X ⟶ Z) : Nonempty (Prestack.point k ⟶ localSystems X Z) :=
  let g : (InfinityCat.arrowsOut (schemeDeRham X).obj).obj (Prestack.point k).obj ⟶
      (schemeDeRham X).obj := Over.homMk (pullback.snd _ _) rfl
  ⟨ObjectProperty.homMk (InfinityCat.mappingFibration.ofAdjunct (g ≫ c.hom))⟩

/-- The trivial local systems pull the universal one back to the projection. -/
theorem exists_trivial_systems (X : Over (Spec (CommRingCat.of k))) (Z : Prestack k) :
    ∃ τ : Z.obj ⟶ (localSystems X Z).obj,
      (timesDeRham τ ≫ universalLocalSystem X Z).left =
        pullback.fst Z.obj.hom (schemeDeRham X).obj.hom :=
  InfinityCat.mappingFibration.exists_uncurry_eq_fst (schemeDeRham X).obj Z.obj Z.property

/-- Two points over one animated algebra are a point of the product. -/
theorem exists_pair {U V S : SSet.{u}} (p : U ⟶ S) (q : V ⟶ S) (x : U _⦋0⦌) (y : V _⦋0⦌)
    (h : p.app _ x = q.app _ y) : ∃ z : (pullback p q) _⦋0⦌, (pullback.fst p q).app _ z = x := by
  refine ⟨SSet.yonedaEquiv (pullback.lift (SSet.yonedaEquiv.symm x) (SSet.yonedaEquiv.symm y)
    (SSet.yonedaEquiv.injective (by
      rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply,
        Equiv.apply_symm_apply, h]))), ?_⟩
  rw [← SSet.yonedaEquiv_comp, pullback.lift_fst, Equiv.apply_symm_apply]

/-- A value of a composite is a value of its second map. -/
theorem exists_app_eq {U V W : SSet.{u}} {t : U ⟶ V} {v : V ⟶ W} {f : U ⟶ W} (h : t ≫ v = f)
    {y : U _⦋0⦌} {z : W _⦋0⦌} (hy : f.app _ y = z) : ∃ x, v.app _ x = z :=
  ⟨t.app _ y, by rw [← hy, ← h]; rfl⟩

/-- Every point of `Z`, over any animated algebra, is a value of the universal local system as soon
as `X_dR` has a point over that algebra. -/
theorem exists_value_eq (X : Over (Spec (CommRingCat.of k))) (Z : Prestack k)
    (P : (schemeDeRham X).points _⦋0⦌) (z : Z.points _⦋0⦌)
    (h : Z.proj.app _ z = (schemeDeRham X).proj.app _ P) :
    ∃ x, (universalLocalSystem X Z).left.app _ x = z :=
  let ⟨τ, hτ⟩ := exists_trivial_systems X Z
  let ⟨_, hy⟩ := exists_pair Z.obj.hom (schemeDeRham X).obj.hom z P h
  exists_app_eq (t := (timesDeRham τ).left) hτ hy

/-- Value: on `Spec k` local systems with values in `Z` are `Z`; so for `Z = pt/G` the stack of
local systems on the point is `pt/G`. -/
theorem exists_isEquivalence_of_base (Z : Prestack k) :
    ∃ τ : Z.obj ⟶ (localSystems (Over.mk (𝟙 (Spec (CommRingCat.of k)))) Z).obj,
      InfinityCat.IsEquivalence τ.left :=
  exists_isEquivalence_localSystems k Z

/-- The de Rham prestack of `Spec k` is the point. -/
theorem isIso_base : IsIso (schemeDeRham (Over.mk (𝟙 (Spec (CommRingCat.of k))))).proj :=
  isIso_schemeDeRham_proj k

/-- A local system parametrised by the point is a map from the de Rham prestack to the values. -/
theorem nonempty_point_iff (X : Over (Spec (CommRingCat.of k))) (Z : Prestack k) :
    Nonempty (Prestack.point k ⟶ localSystems X Z) ↔ Nonempty (schemeDeRham X ⟶ Z) := by
  refine ⟨?_, fun ⟨c⟩ => nonempty_point_of_map X Z c⟩
  rintro ⟨f⟩
  let j : (schemeDeRham X).obj ⟶ Over.mk (pullback.snd (Prestack.point k).obj.hom
      (schemeDeRham X).obj.hom ≫ (schemeDeRham X).obj.hom) :=
    Over.homMk (pullback.lift (schemeDeRham X).obj.hom (𝟙 _)
        ((Category.comp_id _).trans (Category.id_comp _).symm))
      ((pullback.lift_snd_assoc _ _ _ _).trans (Category.id_comp _))
  exact ⟨ObjectProperty.homMk (j ≫ timesDeRham f.hom ≫ universalLocalSystem X Z)⟩

/-- Every family of local systems is exactly a pullback of the universal one. -/
theorem exists_timesDeRham_eq (X : Over (Spec (CommRingCat.of k))) (Z T : Prestack k)
    (g : Over.mk (pullback.snd T.obj.hom (schemeDeRham X).obj.hom ≫ (schemeDeRham X).obj.hom) ⟶
      Z.obj) :
    ∃ f : T.obj ⟶ (localSystems X Z).obj, timesDeRham f ≫ universalLocalSystem X Z = g := by
  obtain ⟨r, -, hr, her, -, -, -⟩ :=
    SSet.ArrowRetraction.exists_deformation T.obj.hom (schemeDeRham X).obj.hom T.property
  let h : (InfinityCat.arrowsOut (schemeDeRham X).obj).obj T.obj ⟶ Z.obj :=
    Over.homMk (r ≫ g.left) ((Category.assoc _ _ _).trans ((congrArg (r ≫ ·) (Over.w g)).trans hr))
  refine ⟨InfinityCat.mappingFibration.ofAdjunct h, Over.OverMorphism.ext ?_⟩
  refine (LanglandsTheory.uncurry_eq_pullback_universalLocalSystem _).symm.trans ?_
  rw [← InfinityCat.mappingFibration.constTriple_adjunctMap]
  refine (congrArg (SSet.ArrowRetraction.constTriple _ _ ≫ ·) (congrArg CommaMorphism.left
    (InfinityCat.mappingFibration.adjunct_ofAdjunct h))).trans ?_
  exact ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) her)).trans (Category.id_comp _)

/-- A map to local systems is determined up to homotopy by the pullback of the universal local
system. -/
theorem component_eq_of_timesDeRham_eq (X : Over (Spec (CommRingCat.of k))) (Z T : Prestack k)
    {f f' : T.obj ⟶ (localSystems X Z).obj}
    (h : timesDeRham f ≫ universalLocalSystem X Z = timesDeRham f' ≫ universalLocalSystem X Z) :
    LanglandsTheory.mapComponent f = LanglandsTheory.mapComponent f' :=
  LanglandsTheory.joined_of_universalFamily T (congrArg LanglandsTheory.mapComponent h)

/-- Homotopy classes of maps to local systems are those of families over `T × X_dR`. -/
theorem nonempty_components_equiv (X : Over (Spec (CommRingCat.of k))) (Z T : Prestack k) :
    Nonempty (SSet.π₀ (SSet.overSHom T.obj (localSystems X Z).obj) ≃
      SSet.π₀ (SSet.overSHom
        (Over.mk (pullback.snd T.obj.hom (schemeDeRham X).obj.hom ≫ (schemeDeRham X).obj.hom))
        Z.obj)) :=
  LanglandsTheory.nonempty_components_localSystems_equiv X Z T

/-- Example: with values in `pt/G` every `G`-torsor gives a constant local system on `X`, whose
value at each point of `X_dR` is the torsor. -/
theorem exists_classifyingStack_constant (X : Over (Spec (CommRingCat.of k))) (H : Type u)
    [CommRing H] [HopfAlgebra k H] :
    ∃ (BG : Prestack k) (η : classifyingPoints k H ⟶ BG.obj)
      (c : classifyingPoints k H ⟶ (localSystems X BG).obj),
      IsClassifyingStack k H η ∧
      pullback.lift (pullback.fst (classifyingPoints k H).hom (schemeDeRham X).obj.hom ≫ c.left)
          (pullback.snd _ _)
          ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (Over.w c)).trans pullback.condition)) ≫
          (universalLocalSystem X BG).left =
        pullback.fst (classifyingPoints k H).hom (schemeDeRham X).obj.hom ≫ η.left := by
  have := animatedAlgebras.quasicategory k
  obtain ⟨W, η, h⟩ := exists_isUniversalMapTo_isDerivedStack (classifyingPoints k H)
  obtain ⟨t, ht⟩ := InfinityCat.mappingFibration.exists_uncurry_eq_fst (schemeDeRham X).obj W h.1
  refine ⟨⟨W, h.1⟩, η, η ≫ t, h, ?_⟩
  refine Eq.trans ?_ ((congrArg (pullback.lift (pullback.fst _ _ ≫ η.left) (pullback.snd _ _)
    ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (Over.w η)).trans pullback.condition)) ≫ ·)
      ht).trans (pullback.lift_fst _ _ _))
  refine (congrArg (· ≫ (universalLocalSystem X ⟨W, h.1⟩).left) (pullback.hom_ext ?_ ?_)).trans
    (Category.assoc _ _ _)
  · change _ = (pullback.lift _ _ _ ≫ pullback.lift _ _ _) ≫ pullback.fst _ _
    refine Eq.trans ?_ ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
      (pullback.lift_fst _ _ _)).trans ((Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ t.left) (pullback.lift_fst _ _ _))))).symm
    exact ((pullback.lift_fst _ _ _).trans (congrArg (_ ≫ ·) (Over.comp_left _ _ _ η t))).trans
      (Category.assoc _ _ _).symm
  · change _ = (pullback.lift _ _ _ ≫ pullback.lift _ _ _) ≫ pullback.snd _ _
    simp only [Category.assoc, pullback.lift_snd]

/-- The value of a local system at a section of `X_dR`. -/
abbrev valueAt {X : Over (Spec (CommRingCat.of k))} {Z : Prestack k}
    (f : (Prestack.point k).obj ⟶ (localSystems X Z).obj)
    (s : Over.mk (𝟙 (animatedAlgebras k : SSet.{u + 1})) ⟶ (schemeDeRham X).obj) :
    (animatedAlgebras k : SSet.{u + 1}) ⟶ Z.points :=
  pullback.lift f.left s.left ((Over.w f).trans (Over.w s).symm) ≫ (universalLocalSystem X Z).left

/-- The value of a local system at a section is that of its family over `X_dR`. -/
theorem valueAt_eq {X : Over (Spec (CommRingCat.of k))} {Z : Prestack k}
    (f : (Prestack.point k).obj ⟶ (localSystems X Z).obj)
    (s : Over.mk (𝟙 (animatedAlgebras k : SSet.{u + 1})) ⟶ (schemeDeRham X).obj) :
    valueAt f s = pullback.lift (𝟙 (animatedAlgebras k : SSet.{u + 1})) s.left
        ((Category.comp_id _).trans (Over.w s).symm) ≫
      (timesDeRham f ≫ universalLocalSystem X Z).left := by
  refine (congrArg (· ≫ (universalLocalSystem X _).left) (pullback.hom_ext ?_ ?_)).trans
    (Category.assoc _ _ _)
  · refine (pullback.lift_fst _ _ _).trans ?_
    exact ((Category.id_comp _).symm.trans (congrArg (· ≫ f.left)
      (pullback.lift_fst _ _ _).symm)).trans ((Category.assoc _ _ _).trans
        ((congrArg (_ ≫ ·) (pullback.lift_fst _ _ _).symm).trans (Category.assoc _ _ _).symm))
  · exact (pullback.lift_snd _ _ _).trans ((pullback.lift_snd _ _ _).symm.trans
      ((congrArg (_ ≫ ·) (pullback.lift_snd _ _ _).symm).trans (Category.assoc _ _ _).symm))

/-- The tautological local system with values in `X_dR` has at each point that point as value. -/
theorem exists_valueAt_eq (X : Over (Spec (CommRingCat.of k))) :
    ∃ f : (Prestack.point k).obj ⟶ (localSystems X (schemeDeRham X)).obj,
      ∀ s, valueAt f s = s.left := by
  obtain ⟨f, hf⟩ := exists_timesDeRham_eq X (schemeDeRham X) (Prestack.point k)
    (Over.homMk (pullback.snd _ _) rfl)
  exact ⟨f, fun s => (valueAt_eq f s).trans ((congrArg (_ ≫ CommaMorphism.left ·) hf).trans
    (pullback.lift_snd _ _ _))⟩

/-- The constant local system at a point of `Z` has that point as value everywhere. -/
theorem exists_valueAt_const (X : Over (Spec (CommRingCat.of k))) (Z : Prestack k)
    (c : Over.mk (𝟙 (animatedAlgebras k : SSet.{u + 1})) ⟶ Z.obj) :
    ∃ f : (Prestack.point k).obj ⟶ (localSystems X Z).obj, ∀ s, valueAt f s = c.left := by
  obtain ⟨f, hf⟩ := exists_timesDeRham_eq X Z (Prestack.point k)
    (Over.homMk ((pullback.snd _ _ ≫ (schemeDeRham X).obj.hom) ≫ c.left)
      ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (Over.w c)).trans (Category.comp_id _))))
  refine ⟨f, fun s => (valueAt_eq f s).trans ((congrArg (_ ≫ CommaMorphism.left ·) hf).trans ?_)⟩
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ c.left) ?_).trans (Category.id_comp _))
  exact (pullback.lift_snd_assoc _ _ _ _).trans (Over.w s)

/-- The origin and the unit of the de Rham line are different points. -/
theorem exists_sections_ne (k : Type u) [Field k] :
    ∃ (X : Over (Spec (CommRingCat.of k)))
      (s s' : Over.mk (𝟙 (animatedAlgebras k : SSet.{u + 1})) ⟶ (schemeDeRham X).obj),
      s.left ≠ s'.left := by
  have := LanglandsTheory.isIso_from_algSpec_self (k := k)
  let pt : k → (Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶
      (algSpec (CommRingCat.of k)).obj (op (LanglandsTheory.line k))) := fun c =>
    inv (Over.mkIdTerminal.from ((algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k k)))) ≫
      LanglandsTheory.pointsOfSpecEquiv (LanglandsTheory.line k) (CommAlgCat.of k k)
        ((LanglandsTheory.lineHomEquiv (CommAlgCat.of k k)).symm c)
  refine ⟨_, LanglandsTheory.deRhamSection (pt 0), LanglandsTheory.deRhamSection (pt 1),
    fun h => zero_ne_one (α := k) ?_⟩
  exact (LanglandsTheory.lineHomEquiv (CommAlgCat.of k k)).symm.injective ((Equiv.injective _)
    ((cancel_epi _).1 (LanglandsTheory.injective_deRhamSection (Over.OverMorphism.ext h))))

/-- The universal local system distinguishes the origin and the unit of the de Rham line: some
local system has different values there. -/
theorem exists_valueAt_ne (k : Type u) [Field k] :
    ∃ (X : Over (Spec (CommRingCat.of k))) (Z : Prestack k)
      (f : (Prestack.point k).obj ⟶ (localSystems X Z).obj)
      (s s' : Over.mk (𝟙 (animatedAlgebras k : SSet.{u + 1})) ⟶ (schemeDeRham X).obj),
      valueAt f s ≠ valueAt f s' := by
  obtain ⟨X, s, s', h⟩ := exists_sections_ne k
  obtain ⟨f, hf⟩ := exists_valueAt_eq X
  exact ⟨X, schemeDeRham X, f, s, s', by rwa [hf, hf]⟩

/-- A value need not be the point where it is taken: the constant local system at the origin of the
de Rham line has the origin as value at the unit. -/
theorem exists_valueAt_ne_left (k : Type u) [Field k] :
    ∃ (X : Over (Spec (CommRingCat.of k)))
      (f : (Prestack.point k).obj ⟶ (localSystems X (schemeDeRham X)).obj)
      (s : Over.mk (𝟙 (animatedAlgebras k : SSet.{u + 1})) ⟶ (schemeDeRham X).obj),
      valueAt f s ≠ s.left := by
  obtain ⟨X, s, s', h⟩ := exists_sections_ne k
  obtain ⟨f, hf⟩ := exists_valueAt_const X (schemeDeRham X) s
  exact ⟨X, f, s', by rwa [hf]⟩

end LanglandsStatement.LocalSystemSanity

end
