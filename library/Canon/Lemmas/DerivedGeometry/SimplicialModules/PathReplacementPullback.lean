import Canon.DerivedGeometry.SimplicialMonoidalPullback
import Canon.Lemmas.DerivedGeometry.IntegralTransform.MonoidalPullback
import Canon.Lemmas.InfinityCat.CoCartesianSectionsHomotopy
import Canon.Lemmas.InfinityCat.LeftStraighten.FibrewiseEquivalence

/-!
# Quasi-coherent sheaves on path replacements, over any commutative ring

A map of prestacks that is a weak homotopy equivalence on the points of every animated algebra
has an inverse up to homotopies over animated algebras; these act on the simplicial points and
so on quasi-coherent sheaves over any commutative ring.  As forgetting a path is such a map, a
prestack has the sheaves of the path replacement of any map out of it.

The family of modules over simplicial algebras is assumed to be an inner fibration between
quasicategories.

## Main results

* `DerivedGeometry.Prestack.isEquivalence_qcPullback_of_fibrewise`
* `DerivedGeometry.Prestack.isEquivalence_qcMonoidalPullback_incl`
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits SSet

namespace DerivedGeometry.Prestack

variable {k : Type u} [CommRing k] {X Y Z U V : Prestack k}

/-- The map of simplicial points of the identity. -/
theorem simplicialPointsMap_id (Y : Prestack k) : simplicialPointsMap (𝟙 Y) = 𝟙 _ := by
  rw [← cancel_mono (simplicialPointsOf Y).ι, simplicialPointsMap, Subcomplex.lift_ι,
    Category.id_comp]
  change (simplicialPointsOf Y).ι ≫ (𝟙 Y.points) ▷ _ = _
  rw [id_whiskerRight, Category.comp_id]

/-- The map of simplicial points of a composite. -/
theorem simplicialPointsMap_comp (f : X ⟶ Y) (g : Y ⟶ Z) :
    simplicialPointsMap (f ≫ g) = simplicialPointsMap f ≫ simplicialPointsMap g := by
  rw [← cancel_mono (simplicialPointsOf Z).ι, Category.assoc, simplicialPointsMap,
    simplicialPointsMap, simplicialPointsMap, Subcomplex.lift_ι, Subcomplex.lift_ι,
    Subcomplex.lift_ι_assoc, Category.assoc, ← comp_whiskerRight]
  rfl

/-- A homotopy of maps of points over animated algebras carries pairs of a simplicial point and
a parameter to simplicial points. -/
theorem range_simplicialPointsHomotopy_le (h : X.points ⊗ Δ[1] ⟶ Y.points)
    (hh : h ≫ Y.proj = fst _ _ ≫ X.proj) :
    Subcomplex.range (lift (((simplicialPointsOf X).ι ≫ fst _ _) ▷ Δ[1] ≫ h)
      (fst _ _ ≫ simplicialPointsOf.algebra X)) ≤ simplicialPointsOf Y := by
  rintro d _ ⟨z, rfl⟩
  have h1 := ConcreteCategory.congr_hom (NatTrans.congr_app hh d)
    ((((simplicialPointsOf X).ι ≫ fst _ _) ▷ Δ[1]).app d z)
  exact h1.trans z.1.2

/-- The homotopy that a homotopy of maps of prestacks induces on simplicial points, constant on
the simplicial algebras. -/
noncomputable def simplicialPointsHomotopy (h : X.points ⊗ Δ[1] ⟶ Y.points)
    (hh : h ≫ Y.proj = fst _ _ ≫ X.proj) :
    (simplicialPointsOf X : SSet.{u + 1}) ⊗ Δ[1] ⟶ simplicialPointsOf Y :=
  Subcomplex.lift (lift (((simplicialPointsOf X).ι ≫ fst _ _) ▷ Δ[1] ≫ h)
    (fst _ _ ≫ simplicialPointsOf.algebra X)) (range_simplicialPointsHomotopy_le h hh)

/-- The homotopy of simplicial points keeps the simplicial algebra. -/
theorem simplicialPointsHomotopy_algebra (h : X.points ⊗ Δ[1] ⟶ Y.points)
    (hh : h ≫ Y.proj = fst _ _ ≫ X.proj) :
    simplicialPointsHomotopy h hh ≫ simplicialPointsOf.algebra Y =
      fst _ _ ≫ simplicialPointsOf.algebra X := by
  rw [simplicialPointsHomotopy, Subcomplex.lift_ι_assoc, lift_snd]

/-- The simplicial points along the start of a homotopy. -/
theorem ι₀_simplicialPointsHomotopy (h : Y.points ⊗ Δ[1] ⟶ Y.points)
    (hh : h ≫ Y.proj = fst _ _ ≫ Y.proj) {f : Y ⟶ Y} (h₀ : ι₀ ≫ h = Hom.points f) :
    ι₀ ≫ simplicialPointsHomotopy h hh = simplicialPointsMap f := by
  rw [← cancel_mono (simplicialPointsOf Y).ι, Category.assoc, simplicialPointsHomotopy,
    Subcomplex.lift_ι, simplicialPointsMap, Subcomplex.lift_ι]
  apply CartesianMonoidalCategory.hom_ext
  · simp only [Category.assoc, lift_fst, whiskerRight_fst, ι₀_comp_assoc, h₀]
  · simp only [Category.assoc, lift_snd, whiskerRight_snd, ι₀_fst_assoc]

/-- The simplicial points along the end of a homotopy. -/
theorem ι₁_simplicialPointsHomotopy (h : Y.points ⊗ Δ[1] ⟶ Y.points)
    (hh : h ≫ Y.proj = fst _ _ ≫ Y.proj) {f : Y ⟶ Y} (h₁ : ι₁ ≫ h = Hom.points f) :
    ι₁ ≫ simplicialPointsHomotopy h hh = simplicialPointsMap f := by
  rw [← cancel_mono (simplicialPointsOf Y).ι, Category.assoc, simplicialPointsHomotopy,
    Subcomplex.lift_ι, simplicialPointsMap, Subcomplex.lift_ι]
  apply CartesianMonoidalCategory.hom_ext
  · simp only [Category.assoc, lift_fst, whiskerRight_fst, ι₁_comp_assoc, h₁]
  · simp only [Category.assoc, lift_snd, whiskerRight_snd, ι₁_fst_assoc]

variable [InnerFibration (simplicialModuleFamilyProj k)]
  [SSet.Quasicategory (simplicialModuleFamily k)]

/-- Pullback of sheaves along a map of prestacks that is a weak homotopy equivalence on the
points of every animated algebra is an equivalence, also over pointed finite sets. -/
theorem isEquivalence_qcPullback_of_fibrewise (f : Y ⟶ Z)
    (hf : ∀ A : (animatedAlgebras k) _⦋0⦌, HigherCat.IsWeakEquivalence
      (pullback.map Y.proj (SSet.const (X := Δ[0]) A) Z.proj (SSet.const A) (Hom.points f) (𝟙 _)
        (𝟙 _) ((Category.comp_id _).trans (Hom.points_proj f).symm)
        ((Category.comp_id _).trans (Category.id_comp _).symm))) :
    InfinityCat.IsEquivalence (qcPullback f) ∧
      InfinityCat.IsEquivalenceOver (qcProj Z) (qcProj Y) (qcPullback f) := by
  obtain ⟨g, hg, ⟨Φ, hΦ₀, hΦ₁, hΦ⟩, Ψ, hΨ₀, hΨ₁, hΨ⟩ :=
    SSet.leftFibrations.exists_inverse_over Y.property Z.property (Hom.points f)
      (Hom.points_proj f) hf
  let g' : Z ⟶ Y := ObjectProperty.homMk (Over.homMk g hg)
  have : SSet.Quasicategory InfinityCat.NFin.{u + 1} :=
    inferInstanceAs (SSet.Quasicategory (nerve InfinityCat.FinPtd.{u + 1}))
  refine InfinityCat.isEquivalence_of_homotopyEquivalence_over (simplicialModuleFamilyProj k)
    (a := simplicialPointsMap f) (b := simplicialPointsMap g')
    (by rw [← comp_whiskerRight, simplicialPointsMap_algebra])
    (simplicialPointsHomotopy Ψ hΨ) ?_ ?_ ?_ (simplicialPointsHomotopy Φ hΦ) ?_ ?_ ?_
    (qcPullback f) ?_
  · rw [ι₀_simplicialPointsHomotopy Ψ hΨ (f := 𝟙 Z) hΨ₀, simplicialPointsMap_id]
  · rw [ι₁_simplicialPointsHomotopy Ψ hΨ (f := g' ≫ f) hΨ₁, simplicialPointsMap_comp]
  · rw [← comp_whiskerRight, simplicialPointsHomotopy_algebra, comp_whiskerRight]
  · rw [ι₀_simplicialPointsHomotopy Φ hΦ (f := f ≫ g') hΦ₀, simplicialPointsMap_comp]
  · rw [ι₁_simplicialPointsHomotopy Φ hΦ (f := 𝟙 Y) hΦ₁, simplicialPointsMap_id]
  · rw [← comp_whiskerRight, simplicialPointsHomotopy_algebra, comp_whiskerRight]
  · simp [qcPullback, InfinityCat.coCartesianSectionsRestrict]
    rfl

/-- A prestack has the sheaves of the path replacement of any map out of it, over any commutative
ring. -/
theorem isEquivalence_qcMonoidalPullback_incl (g : U ⟶ V) :
    InfinityCat.IsEquivalence (qcMonoidalPullback (pathReplacement.incl g)) := by
  have : InnerFibration (qcProj U) :=
    InfinityCat.innerFibration_familiesProj inferInstance
  have : InnerFibration (qcProj (pathReplacement g)) :=
    InfinityCat.innerFibration_familiesProj inferInstance
  have := InfinityCat.quasicategory_nDelta_one.{u + 1}
  refine (isEquivalence_qcPullback_of_fibrewise (pathReplacement.incl g) fun A => ?_).2
    |>.isEquivalence_baseChange (IsPullback.of_hasPullback _ _) (IsPullback.of_hasPullback _ _)
      (pullback.lift_fst _ _ _) (qcMonoidalPullback_proj _)
  exact pathReplacement.isWeakEquivalence_fibre_incl g A

end DerivedGeometry.Prestack
