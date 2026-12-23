import Canon.DerivedGeometry.SchemePoints
import Mathlib.AlgebraicGeometry.Morphisms.Finite
import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.CategoryTheory.Limits.Types.Filtered
import Mathlib.FieldTheory.Minpoly.Field

/-!
# Infinitely many points as an ind-scheme

Over a field the union of the finite subsets of an infinite set of points is a union of proper
schemes along closed immersions.  It is not the colimit of a finite diagram of quasi-compact schemes
of finite type, not even on reduced algebras of finite type: every element over such an algebra has
only finitely many values at the points of the algebra, while finitely many elements give all points
of such a colimit.

## Main definitions and results

* `DerivedGeometry.pointsDiagram K`: the finite subsets, with
  `DerivedGeometry.isClosedImmersion_pointsDiagram` and `DerivedGeometry.isProper_pointsDiagram`.
* `DerivedGeometry.infinitePoints K`: their union.
* `DerivedGeometry.false_of_iso_infinitePoints`: it is no finite colimit.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry Opposite

noncomputable section

namespace DerivedGeometry

variable {K : Type u} [Field K] {Y : Over (Spec (CommRingCat.of K))}

/-- The points over a field of an affine open of finite type are values of one reduced point. -/
theorem exists_reduced_point {C : CommRingCat.{u}} (g : Spec C ⟶ Y.left) [IsOpenImmersion g]
    [LocallyOfFiniteType Y.hom] :
    ∃ (B : CommAlgCat.{u} K) (y : (algSpec (CommRingCat.of K)).obj (op B) ⟶ Y),
      (Algebra.FiniteType K B ∧ IsReduced B) ∧
      ∀ z : (algSpec (CommRingCat.of K)).obj (op (CommAlgCat.of K K)) ⟶ Y,
        Set.range z.left ⊆ Set.range g →
          ∃ b : B ⟶ CommAlgCat.of K K, (algSpec (CommRingCat.of K)).map b.op ≫ y = z := by
  obtain ⟨ψ, hψ⟩ := Spec.map_surjective (g ≫ Y.hom)
  let : Algebra K C := ψ.hom.toAlgebra
  have hC : Algebra.FiniteType K C := RingHom.finiteType_algebraMap.1
    ((HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).1
      (hψ ▸ (inferInstance : LocallyOfFiniteType (g ≫ Y.hom))))
  let π : (C : Type u) →ₐ[K] C ⧸ nilradical C := Ideal.Quotient.mkₐ K _
  have hπ : Function.Surjective π := Ideal.Quotient.mkₐ_surjective K _
  refine ⟨CommAlgCat.of K (C ⧸ nilradical C),
    Over.homMk (Spec.map (CommRingCat.ofHom π.toRingHom) ≫ g) ((Category.assoc _ _ _).trans
      ((congrArg _ hψ.symm).trans (Spec.map_comp _ _).symm)),
    ⟨hC.of_surjective π hπ, (Ideal.isRadical_iff_quotient_reduced _).1 (Ideal.radical_isRadical _)⟩,
    fun z hz => ?_⟩
  let z' : Spec (CommRingCat.of K) ⟶ Y.left := z.left
  have hz' : z' ≫ Y.hom = 𝟙 _ := (Over.w z).trans (Spec.map_id _)
  obtain ⟨β, hβ⟩ := Spec.map_surjective (IsOpenImmersion.lift g z' hz)
  have hg : Spec.map β ≫ g = z' := hβ ▸ IsOpenImmersion.lift_fac g z' hz
  have hβ' : ψ ≫ β = 𝟙 _ := Spec.map_injective (by
    rw [Spec.map_comp, hψ, ← Category.assoc, hg, hz', Spec.map_id])
  let βₐ : (C : Type u) →ₐ[K] K :=
    { β.hom with commutes' := fun r => ConcreteCategory.congr_hom hβ' r }
  have h0 : ∀ a ∈ nilradical C, βₐ a = 0 := fun a ha =>
    ((mem_nilradical.1 ha).map βₐ).eq_zero
  refine ⟨CommAlgCat.ofHom (Ideal.Quotient.liftₐ (nilradical C) βₐ h0),
    Over.OverMorphism.ext (Eq.trans ?_ hg)⟩
  refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ g) ?_)
  exact (Spec.map_comp _ _).symm

/-- The points over a field of a quasi-compact scheme of finite type are values of finitely many
reduced points. -/
theorem exists_finite_reduced_points [CompactSpace Y.left] [LocallyOfFiniteType Y.hom] :
    ∃ (I : Type u) (_ : Finite I) (B : I → CommAlgCat.{u} K)
      (y : ∀ i, (algSpec (CommRingCat.of K)).obj (op (B i)) ⟶ Y),
      (∀ i, Algebra.FiniteType K (B i) ∧ IsReduced (B i)) ∧
      ∀ z : (algSpec (CommRingCat.of K)).obj (op (CommAlgCat.of K K)) ⟶ Y,
        ∃ (i : I) (b : B i ⟶ CommAlgCat.of K K),
          (algSpec (CommRingCat.of K)).map b.op ≫ y i = z := by
  let 𝒰 := Y.left.affineCover.finiteSubcover
  have h𝒰 (i : 𝒰.I₀) := @exists_reduced_point K _ Y _ (𝒰.f i) (𝒰.map_prop i) _
  choose B y hB hy using h𝒰
  refine ⟨𝒰.I₀, inferInstance, B, y, hB, fun z => ?_⟩
  let z' : Spec (CommRingCat.of K) ⟶ Y.left := z.left
  let x₀ : Spec (CommRingCat.of K) := (⊥ : PrimeSpectrum K)
  obtain ⟨i, x, hx⟩ := 𝒰.exists_eq (z' x₀)
  obtain ⟨b, hb⟩ := hy i z (by
    rintro _ ⟨w, rfl⟩
    exact ⟨x, hx.trans (congrArg z' (Subsingleton.elim (α := PrimeSpectrum K) x₀ w))⟩)
  exact ⟨i, b, hb⟩

/-- An element of a colimit of functors of points comes from a point of one of the schemes. -/
theorem exists_stage {J : Type u} [SmallCategory J] (D : J ⥤ Over (Spec (CommRingCat.of K)))
    (B : CommAlgCat.{u} K)
    (x : (colimit (D ⋙ Scheme.schemePoints (CommRingCat.of K))).obj B) :
    ∃ (a : J) (y : (algSpec (CommRingCat.of K)).obj (op B) ⟶ D.obj a),
      (colimit.ι (D ⋙ Scheme.schemePoints (CommRingCat.of K)) a).app B y = x :=
  Types.jointly_surjective_of_isColimit (isColimitOfPreserves
    ((CategoryTheory.evaluation (CommAlgCat.{u} K) (Type u)).obj B) (colimit.isColimit _)) x

/-- The values over `K` of an element over `B`. -/
def values (F : CommAlgCat.{u} K ⥤ Type u) {B : CommAlgCat.{u} K} (y : F.obj B) :
    Set (F.obj (CommAlgCat.of K K)) :=
  Set.range fun b : B ⟶ CommAlgCat.of K K => F.map b y

/-- The colimit of a finite diagram of quasi-compact schemes of finite type has finitely many points
over `K` if every element over a reduced algebra of finite type has finitely many values. -/
theorem finite_points_of_finite_values {J : Type u} [SmallCategory J] [Finite J]
    (D : J ⥤ Over (Spec (CommRingCat.of K))) [∀ a, CompactSpace (D.obj a).left]
    [∀ a, LocallyOfFiniteType (D.obj a).hom]
    (h : ∀ B : CommAlgCat.{u} K, Algebra.FiniteType K B ∧ IsReduced B →
      ∀ y : (colimit (D ⋙ Scheme.schemePoints (CommRingCat.of K))).obj B, (values _ y).Finite) :
    Finite ((colimit (D ⋙ Scheme.schemePoints (CommRingCat.of K))).obj (CommAlgCat.of K K)) := by
  choose I hI B y hB hy using fun a => exists_finite_reduced_points (Y := D.obj a)
  refine Set.finite_univ_iff.1 ((Set.finite_iUnion fun p : Σ a, I a => h (B p.1 p.2) (hB p.1 p.2)
    ((colimit.ι (D ⋙ Scheme.schemePoints (CommRingCat.of K)) p.1).app _ (y p.1 p.2))).subset
      fun x _ => ?_)
  obtain ⟨a, z, rfl⟩ := exists_stage D _ x
  obtain ⟨i, b, rfl⟩ := hy a z
  exact Set.mem_iUnion.2 ⟨⟨a, i⟩, b, (ConcreteCategory.congr_hom
    ((colimit.ι (D ⋙ Scheme.schemePoints (CommRingCat.of K)) a).naturality b) (y a i)).symm⟩

variable (K)

/-- The functions on finite sets, with their restrictions. -/
def functionsOnFinset : Finset (ULift.{u} ℕ) ⥤ (CommAlgCat.{u} K)ᵒᵖ where
  obj s := op (CommAlgCat.of K (s → K))
  map {s t} h := (CommAlgCat.ofHom (AlgHom.pi fun i : s => Pi.evalAlgHom K (fun _ : t => K)
    ⟨i, leOfHom h i.2⟩)).op

/-- Finite sets of points, with their inclusions. -/
def pointsDiagram : Finset (ULift.{u} ℕ) ⥤ Over (Spec (CommRingCat.of K)) :=
  functionsOnFinset K ⋙ algSpec (CommRingCat.of K)

/-- The inclusions are closed immersions. -/
theorem isClosedImmersion_pointsDiagram {s t : Finset (ULift.{u} ℕ)} (h : s ⟶ t) :
    IsClosedImmersion ((pointsDiagram K).map h).left :=
  IsClosedImmersion.spec_of_surjective (CommRingCat.ofHom (AlgHom.pi fun i : s =>
    Pi.evalAlgHom K (fun _ : t => K) ⟨i, leOfHom h i.2⟩).toRingHom) fun f => by
      classical
      exact ⟨fun j => if hj : j.1 ∈ s then f ⟨j, hj⟩ else 0, funext fun i => dif_pos i.2⟩

/-- Finite sets of points are proper. -/
theorem isProper_pointsDiagram (s : Finset (ULift.{u} ℕ)) :
    IsProper ((pointsDiagram K).obj s).hom :=
  have : IsFinite ((pointsDiagram K).obj s).hom :=
    (IsFinite.SpecMap_iff (CommRingCat.ofHom (algebraMap K (s → K)))).2
      (RingHom.finite_algebraMap.2 inferInstance)
  inferInstance

/-- The infinite set of points. -/
abbrev infinitePoints : CommAlgCat.{u} K ⥤ Type u :=
  colimit (pointsDiagram K ⋙ Scheme.schemePoints (CommRingCat.of K))

/-- A finite set of points has finitely many points over `K`. -/
theorem finite_hom_pointsDiagram (s : Finset (ULift.{u} ℕ)) :
    Finite ((algSpec (CommRingCat.of K)).obj (op (CommAlgCat.of K K)) ⟶ (pointsDiagram K).obj s) :=
  have : Finite (op (CommAlgCat.of K K) ⟶ op (CommAlgCat.of K (s → K))) :=
    Finite.of_injective (β := (s → K) →ₐ[K] K) (fun f => f.unop.hom) fun _ _ h =>
      Quiver.Hom.unop_inj (CommAlgCat.hom_ext h)
  Finite.of_surjective (α := (op (CommAlgCat.of K K) ⟶ op (CommAlgCat.of K (s → K))))
    (algSpec (CommRingCat.of K)).map
    (algSpec.fullyFaithful (R := CommRingCat.of K)).map_surjective

variable {K} in
/-- An element over `B` has finitely many values over `K`. -/
theorem finite_values_infinitePoints {B : CommAlgCat.{u} K} (y : (infinitePoints K).obj B) :
    (values _ y).Finite := by
  obtain ⟨s, y, rfl⟩ := exists_stage (pointsDiagram K) B y
  have := finite_hom_pointsDiagram K s
  let ι := colimit.ι (pointsDiagram K ⋙ Scheme.schemePoints (CommRingCat.of K)) s
  refine (Set.finite_range fun z : (algSpec (CommRingCat.of K)).obj (op (CommAlgCat.of K K)) ⟶
    (pointsDiagram K).obj s => ι.app (CommAlgCat.of K K) z).subset ?_
  rintro _ ⟨b, rfl⟩
  exact ⟨_, ConcreteCategory.congr_hom (ι.naturality b) y⟩

/-- The value at `n`. -/
def valueAt (n : ULift.{u} ℕ) : op (CommAlgCat.of K K) ⟶ (functionsOnFinset K).obj {n} :=
  (CommAlgCat.ofHom (Pi.evalAlgHom K (fun _ : ({n} : Finset (ULift.{u} ℕ)) => K)
    ⟨n, Finset.mem_singleton_self n⟩)).op

/-- There are infinitely many points over `K`. -/
theorem infinite_infinitePoints : Infinite ((infinitePoints K).obj (CommAlgCat.of K K)) := by
  classical
  refine Infinite.of_injective (fun n : ULift.{u} ℕ => (colimit.ι (pointsDiagram K ⋙
    Scheme.schemePoints (CommRingCat.of K)) {n}).app (CommAlgCat.of K K)
      ((algSpec (CommRingCat.of K)).map (valueAt K n))) fun n m h => ?_
  obtain ⟨t, f, g, e⟩ := (Types.FilteredColimit.isColimit_eq_iff _ (isColimitOfPreserves
    ((CategoryTheory.evaluation (CommAlgCat.{u} K) (Type u)).obj (CommAlgCat.of K K))
      (colimit.isColimit (pointsDiagram K ⋙ Scheme.schemePoints (CommRingCat.of K))))).1 h
  have e' : valueAt K n ≫ (functionsOnFinset K).map f = valueAt K m ≫ (functionsOnFinset K).map g :=
    (algSpec.fullyFaithful (R := CommRingCat.of K)).map_injective
      (((algSpec (CommRingCat.of K)).map_comp (valueAt K n) ((functionsOnFinset K).map f)).trans
        (e.trans ((algSpec (CommRingCat.of K)).map_comp (valueAt K m)
          ((functionsOnFinset K).map g)).symm))
  have h' := congrArg (fun z : op (CommAlgCat.of K K) ⟶ (functionsOnFinset K).obj t =>
    z.unop.hom fun i : t => if i.1 = n then (1 : K) else 0) e'
  by_contra hnm
  exact one_ne_zero (α := K) ((if_pos rfl).symm.trans (h'.trans (if_neg (Ne.symm hnm))))

variable {K}

/-- **Infinitely many points are no finite colimit** of quasi-compact schemes of finite type, not
even on reduced algebras of finite type. -/
theorem false_of_iso_infinitePoints {P : ObjectProperty (CommAlgCat.{u} K)}
    (hP : ∀ B : CommAlgCat.{u} K, Algebra.FiniteType K B ∧ IsReduced B → P B)
    {J : Type u} [SmallCategory J] [Finite J] (D : J ⥤ Over (Spec (CommRingCat.of K)))
    [∀ a, CompactSpace (D.obj a).left] [∀ a, LocallyOfFiniteType (D.obj a).hom]
    (τ : P.ι ⋙ colimit (D ⋙ Scheme.schemePoints (CommRingCat.of K)) ⟶ P.ι ⋙ infinitePoints K)
    (hτ : ∀ B, Function.Bijective (τ.app B)) : False := by
  let R : P.FullSubcategory := ⟨CommAlgCat.of K K,
    hP _ ⟨(inferInstance : Algebra.FiniteType K K), (inferInstance : IsReduced K)⟩⟩
  have hD := finite_points_of_finite_values D fun B hB y => by
    refine Set.Finite.of_finite_image (f := τ.app R)
      ((finite_values_infinitePoints (τ.app ⟨B, hP B hB⟩ y)).subset ?_) (hτ R).1.injOn
    rintro _ ⟨_, ⟨b, rfl⟩, rfl⟩
    exact ⟨b, (NatTrans.naturality_apply τ (X := ⟨B, hP B hB⟩) (Y := R)
      (ObjectProperty.homMk b) y).symm⟩
  exact @not_surjective_finite_infinite _ _ hD (infinite_infinitePoints K) (τ.app R) (hτ R).2

end DerivedGeometry

end
