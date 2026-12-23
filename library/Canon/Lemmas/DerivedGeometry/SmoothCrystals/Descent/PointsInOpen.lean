import Canon.Lemmas.AlgebraicGeometry.SmoothLifting
import Canon.Lemmas.CategoryTheory.UniversalArrowSquare
import Canon.Lemmas.DerivedGeometry.SmoothCrystals.Points.ReductionPoints
import Mathlib.AlgebraicGeometry.Morphisms.Affine
import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory

/-!
# Classical points in an affine open are reflective

Let `X` be smooth and separated over a field `k`.  A classical point of its de Rham prestack lifts
to a map `l` from the spectrum of its algebra to `X`; for an affine open `W` of `X` the open
`l⁻¹ W` is the spectrum of an algebra of finite type, and restriction to it is universal among
the maps to classical points in `W`.

## Main results

* `DerivedGeometry.ReductionPoint.exists_lift`;
* `DerivedGeometry.ReductionPoint.landsIn W`, with `landsIn_target_iff`;
* `DerivedGeometry.ReductionPoint.exists_isUniversalArrowTo_landsIn`;
* `DerivedGeometry.ReductionPoint.isOpenImmersion_of_isUniversalArrowTo`,
  `DerivedGeometry.ReductionPoint.range_of_isUniversalArrowTo`.
-/

universe u

noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open DerivedGeometry.DeRhamLine (finiteTypeAlgebras)

namespace DerivedGeometry.ReductionPoint

variable {k : Type u} [Field k]

/-- The inclusion of the spectrum of the reduction of an algebra. -/
abbrev reductionInclusion (A : CommAlgCat.{u} k) :
    (algSpec (CommRingCat.of k)).obj (op ((CommAlgCat.nilradicalReduction k).obj A)) ⟶
      (algSpec (CommRingCat.of k)).obj (op A) :=
  (algSpec (CommRingCat.of k)).map ((CommAlgCat.toReduction k).app A).op

/-- The inclusions of the reductions are natural. -/
theorem reductionInclusion_naturality {A B : CommAlgCat.{u} k} (f : A ⟶ B) :
    (algSpec (CommRingCat.of k)).map ((CommAlgCat.nilradicalReduction k).map f).op ≫
        reductionInclusion A =
      reductionInclusion B ≫ (algSpec (CommRingCat.of k)).map f.op :=
  ((algSpec (CommRingCat.of k)).map_comp ((CommAlgCat.nilradicalReduction k).map f).op
      ((CommAlgCat.toReduction k).app A).op).symm.trans
    ((congrArg (fun φ => (algSpec (CommRingCat.of k)).map (Quiver.Hom.op φ))
      ((CommAlgCat.toReduction k).naturality f).symm).trans
        ((algSpec (CommRingCat.of k)).map_comp ((CommAlgCat.toReduction k).app B).op f.op))

/-- The inclusion of the reduction is surjective on points. -/
theorem surjective_reductionInclusion (A : CommAlgCat.{u} k) :
    Function.Surjective (reductionInclusion A).left := by
  intro (p : PrimeSpectrum A)
  have hp : p ∈ Set.range (PrimeSpectrum.comap (Ideal.Quotient.mk (nilradical A))) := by
    rw [range_comap_of_surjective _ _ Ideal.Quotient.mk_surjective, Ideal.mk_ker]
    exact (PrimeSpectrum.mem_zeroLocus _ _).2 (nilradical_le_prime p.asIdeal)
  exact hp

variable {X : Over (Spec (CommRingCat.of k))}

/-- A classical point lifts to a map from the spectrum of its algebra. -/
theorem exists_lift [Smooth X.hom] [IsSeparated X.hom] (z : ReductionPoint X) :
    ∃ l : (algSpec (CommRingCat.of k)).obj (op z.1.obj) ⟶ X,
      reductionInclusion z.1.obj ≫ l = z.2 := by
  have : Algebra.FiniteType k z.1.obj := z.1.property
  have : IsNoetherianRing z.1.obj := Algebra.FiniteType.isNoetherianRing k z.1.obj
  obtain ⟨l, hl, hlk⟩ := Smooth.exists_lift_of_surjective X.hom
    (CommRingCat.ofHom (Ideal.Quotient.mk (nilradical z.1.obj))) Ideal.Quotient.mk_surjective
    (by rw [CommRingCat.hom_ofHom, Ideal.mk_ker]; exact IsNoetherianRing.isNilpotent_nilradical _)
    z.2.left ((algSpec (CommRingCat.of k)).obj (op z.1.obj)).hom
    ((Over.w z.2).trans (Over.w (reductionInclusion z.1.obj)).symm)
  exact ⟨Over.homMk l hlk, Over.OverMorphism.ext hl⟩

/-- The classical points whose image lies in an open. -/
def landsIn (W : X.left.Opens) : ObjectProperty (ReductionPoint X) :=
  fun z => z.2.left ⁻¹ᵁ W = ⊤

variable {W : X.left.Opens} {z : ReductionPoint X}

/-- The target of a map of points lands in `W` when the map of spectra lands in the inverse image
of `W` under a lift of the source. -/
theorem landsIn_target_iff {l : (algSpec (CommRingCat.of k)).obj (op z.1.obj) ⟶ X}
    (hl : reductionInclusion z.1.obj ≫ l = z.2) {v : ReductionPoint X} (f : z ⟶ v) :
    landsIn W v ↔ Set.range ((algSpec (CommRingCat.of k)).map f.val.hom.op).left ⊆
      (l.left ⁻¹ᵁ W : Set _) := by
  have hv : v.2 = reductionInclusion v.1.obj ≫ (algSpec (CommRingCat.of k)).map f.val.hom.op ≫
      l := by
    rw [← Category.assoc, ← reductionInclusion_naturality, Category.assoc, hl]
    exact f.property.symm
  constructor
  · rintro hW _ ⟨p, rfl⟩
    obtain ⟨q, rfl⟩ := surjective_reductionInclusion v.1.obj p
    have hq : q ∈ v.2.left ⁻¹ᵁ W := (show v.2.left ⁻¹ᵁ W = ⊤ from hW) ▸ trivial
    rw [hv] at hq
    exact hq
  · intro h
    refine eq_top_iff.2 fun q _ => ?_
    change v.2.left q ∈ W
    rw [hv]
    exact h ⟨(reductionInclusion v.1.obj).left q, rfl⟩

omit [Field k] in
/-- A factorisation after a fully faithful contravariant functor is one before it. -/
private theorem exists_comp_eq_of_map {C D : Type*} [Category C] [Category D] {F : Cᵒᵖ ⥤ D}
    (hF : F.FullyFaithful) {A B V : C} (φ : A ⟶ B) (f : A ⟶ V) (m : F.obj (op V) ⟶ F.obj (op B))
    (h : m ≫ F.map φ.op = F.map f.op) : ∃ g : B ⟶ V, φ ≫ g = f :=
  ⟨(hF.preimage m).unop, Quiver.Hom.op_inj (hF.map_injective (by
    rw [op_comp, F.map_comp, Quiver.Hom.op_unop, hF.map_preimage, h]))⟩

/-- **Classical points in an affine open are reflective**, by restriction to the inverse image
of the open under a lift. -/
theorem exists_isUniversalArrowTo_landsIn [IsSeparated X.hom] (hW : IsAffineOpen W)
    (l : (algSpec (CommRingCat.of k)).obj (op z.1.obj) ⟶ X)
    (hl : reductionInclusion z.1.obj ≫ l = z.2) :
    ∃ (N : (landsIn W).FullSubcategory) (η : z ⟶ (landsIn W).ι.obj N),
      (landsIn W).ι.IsUniversalArrowTo η ∧
        IsOpenImmersion ((algSpec (CommRingCat.of k)).map η.val.hom.op).left ∧
        Set.range ((algSpec (CommRingCat.of k)).map η.val.hom.op).left =
          (l.left ⁻¹ᵁ W : Set _) := by
  have : Algebra.FiniteType k z.1.obj := z.1.property
  let S : Over (Spec (CommRingCat.of k)) := (algSpec (CommRingCat.of k)).obj (op z.1.obj)
  have : IsAffine S.left :=
    inferInstanceAs (IsAffine (Spec (CommRingCat.of z.1.obj)))
  have : IsAffineHom (l.left ≫ X.hom) := by rw [Over.w]; infer_instance
  have : IsAffineHom l.left := IsAffineHom.of_comp l.left X.hom
  let U := l.left ⁻¹ᵁ W
  have hU : IsAffineOpen U := hW.preimage l.left
  let ψ := Spec.preimage (hU.isoSpec.inv ≫ U.ι ≫ S.hom)
  let _ : Algebra k Γ(S.left, U) := ψ.hom.toAlgebra
  let B : CommAlgCat.{u} k := CommAlgCat.of k Γ(S.left, U)
  have hB : Algebra.FiniteType k B := by
    have : LocallyOfFiniteType S.hom := by
      change LocallyOfFiniteType (Spec.map (CommRingCat.ofHom (algebraMap k z.1.obj)))
      exact HasRingHomProperty.Spec_iff.2 (RingHom.finiteType_algebraMap.2 inferInstance)
    have : LocallyOfFiniteType (Spec.map ψ) := by
      rw [Spec.map_preimage]
      infer_instance
    exact HasRingHomProperty.Spec_iff.1 this
  let j : (algSpec (CommRingCat.of k)).obj (op B) ⟶ S :=
    Over.homMk (hU.isoSpec.inv ≫ U.ι) (by
      change (hU.isoSpec.inv ≫ U.ι) ≫ S.hom = Spec.map ψ
      rw [Spec.map_preimage, Category.assoc])
  let φ : z.1 ⟶ (⟨B, hB⟩ : (finiteTypeAlgebras k).FullSubcategory) :=
    ObjectProperty.homMk ((algSpec.fullyFaithful (R := CommRingCat.of k)).preimage j).unop
  have hφ : (algSpec (CommRingCat.of k)).map φ.hom.op = j :=
    (algSpec.fullyFaithful (R := CommRingCat.of k)).map_preimage j
  let w : ReductionPoint X := ⟨⟨B, hB⟩, (((finiteTypeAlgebras k).ι ⋙
    CommAlgCat.nilradicalReduction k) ⋙
      (Scheme.schemePoints (CommRingCat.of k)).obj X).map φ z.2⟩
  let η : z ⟶ w := ⟨φ, rfl⟩
  have hrange : Set.range ((algSpec (CommRingCat.of k)).map φ.hom.op).left = (U : Set _) := by
    rw [hφ]
    change Set.range (hU.isoSpec.inv ≫ U.ι) = _
    rw [Scheme.Hom.comp_base, TopCat.coe_comp,
      Set.range_comp, Set.range_eq_univ.2 (Surjective.surj (f := hU.isoSpec.inv)), Set.image_univ,
      Scheme.Opens.range_ι]
  have : IsOpenImmersion ((algSpec (CommRingCat.of k)).map φ.hom.op).left := by
    rw [hφ]
    change IsOpenImmersion (hU.isoSpec.inv ≫ U.ι)
    infer_instance
  have hw : landsIn W w := (landsIn_target_iff hl η).2 hrange.le
  refine ⟨⟨w, hw⟩, η, fun v => ⟨fun g h e => ?_, fun f => ?_⟩, this, hrange⟩
  · refine ObjectProperty.hom_ext _ (Subtype.ext (ObjectProperty.hom_ext _ ?_))
    refine Quiver.Hom.op_inj ((algSpec.fullyFaithful (R := CommRingCat.of k)).map_injective
      (Over.OverMorphism.ext ?_))
    have e' := congrArg (fun f : z ⟶ v.obj =>
      ((algSpec (CommRingCat.of k)).map f.val.hom.op).left) e
    simp only [CategoryOfElements.comp_val, ObjectProperty.FullSubcategory.comp_hom, op_comp,
      Functor.map_comp, Over.comp_left] at e'
    exact (cancel_mono ((algSpec (CommRingCat.of k)).map φ.hom.op).left).1 e'
  · let m := ((algSpec (CommRingCat.of k)).map f.val.hom.op).left
    have hm : Set.range m ⊆ Set.range ((algSpec (CommRingCat.of k)).map φ.hom.op).left :=
      ((landsIn_target_iff hl f).1 v.property).trans hrange.ge
    let m' : (algSpec (CommRingCat.of k)).obj (op v.obj.1.obj) ⟶
        (algSpec (CommRingCat.of k)).obj (op B) :=
      Over.homMk (IsOpenImmersion.lift _ m hm) (by
        rw [← Over.w ((algSpec (CommRingCat.of k)).map φ.hom.op),
          IsOpenImmersion.lift_fac_assoc, Over.w]
        rfl)
    obtain ⟨g₀, hg₀⟩ := exists_comp_eq_of_map (algSpec.fullyFaithful (R := CommRingCat.of k))
      φ.hom f.val.hom m' (Over.OverMorphism.ext (IsOpenImmersion.lift_fac _ _ _))
    let g : (⟨B, hB⟩ : (finiteTypeAlgebras k).FullSubcategory) ⟶ v.obj.1 := ObjectProperty.homMk g₀
    have hg : φ ≫ g = f.val := ObjectProperty.hom_ext _ hg₀
    refine ⟨ObjectProperty.homMk ⟨g, ?_⟩, Subtype.ext hg⟩
    refine (Functor.map_comp_apply (((finiteTypeAlgebras k).ι ⋙
      CommAlgCat.nilradicalReduction k) ⋙
        (Scheme.schemePoints (CommRingCat.of k)).obj X) φ g z.2).symm.trans ?_
    rw [hg]
    exact f.property

/-- A universal map to the points in an affine open is an open immersion of spectra. -/
theorem isOpenImmersion_of_isUniversalArrowTo [Smooth X.hom] [IsSeparated X.hom]
    (hW : IsAffineOpen W) {N : (landsIn W).FullSubcategory} {η : z ⟶ (landsIn W).ι.obj N}
    (hη : (landsIn W).ι.IsUniversalArrowTo η) :
    IsOpenImmersion ((algSpec (CommRingCat.of k)).map η.val.hom.op).left := by
  obtain ⟨l, hl⟩ := exists_lift z
  obtain ⟨N', η', hη', hi, -⟩ := exists_isUniversalArrowTo_landsIn hW l hl
  obtain ⟨i, hi'⟩ := (hη' N).2 η
  obtain ⟨j, hj⟩ := (hη N').2 η'
  replace hi' : η' ≫ (landsIn W).ι.map i = η := hi'
  replace hj : η ≫ (landsIn W).ι.map j = η' := hj
  have : IsIso i := ⟨⟨j,
    (hη' N').1 (show η' ≫ _ = η' ≫ _ by
      rw [Functor.map_comp, reassoc_of% hi', hj, CategoryTheory.Functor.map_id, Category.comp_id]),
    (hη N).1 (show η ≫ _ = η ≫ _ by
      rw [Functor.map_comp, reassoc_of% hj, hi', CategoryTheory.Functor.map_id,
        Category.comp_id])⟩⟩
  have : IsIso ((algSpec (CommRingCat.of k)).map (((landsIn W).ι.map i).val.hom.op)).left :=
    inferInstanceAs (IsIso ((((landsIn W).ι ⋙ forget X).op ⋙ algSpec (CommRingCat.of k) ⋙
      Over.forget _).map i.op))
  rw [← hi']
  simp only [CategoryOfElements.comp_val, ObjectProperty.FullSubcategory.comp_hom, op_comp,
    Functor.map_comp, Over.comp_left]
  infer_instance

/-- The image of a universal map to the points in an affine open is the inverse image of the open
under a lift. -/
theorem range_of_isUniversalArrowTo [IsSeparated X.hom] (hW : IsAffineOpen W)
    {N : (landsIn W).FullSubcategory} {η : z ⟶ (landsIn W).ι.obj N}
    (hη : (landsIn W).ι.IsUniversalArrowTo η)
    {l : (algSpec (CommRingCat.of k)).obj (op z.1.obj) ⟶ X}
    (hl : reductionInclusion z.1.obj ≫ l = z.2) :
    Set.range ((algSpec (CommRingCat.of k)).map η.val.hom.op).left = (l.left ⁻¹ᵁ W : Set _) :=
        by
  refine ((landsIn_target_iff hl η).1 N.property).antisymm ?_
  obtain ⟨N', η', -, -, hr⟩ := exists_isUniversalArrowTo_landsIn hW l hl
  obtain ⟨j, hj⟩ := (hη N').2 η'
  rw [← hr, ← hj]
  simp only [CategoryOfElements.comp_val, ObjectProperty.FullSubcategory.comp_hom, op_comp,
    Functor.map_comp, Over.comp_left, Scheme.Hom.comp_base, TopCat.coe_comp]
  exact Set.range_comp_subset_range _ _

end DerivedGeometry.ReductionPoint
