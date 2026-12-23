import Canon.DerivedGeometry.DeRham
import Canon.DerivedGeometry.RestrictedPoints
import Canon.DerivedGeometry.SchemePoints
import Canon.Lemmas.DerivedGeometry.ClassicalEmbed.DiscretePartEquivalence
import Canon.Lemmas.InfinityCat.CoCartesianBaseEquivalence
import Canon.Lemmas.InfinityCat.Corepresenting
import Canon.Lemmas.InfinityCat.ElementsOver
import Canon.Lemmas.InfinityCat.EquivalenceOverBase
import Canon.Lemmas.InfinityCat.HomInitialStronglyInitial
import Canon.Lemmas.InfinityCat.LeftFibrationLocality
import Canon.Lemmas.InfinityCat.StronglyInitialEquivalence

/-!
# Points of an affine scheme over a full subcategory of algebras

For an algebra `R` in a full subcategory of the commutative algebras, the points of the affine
prestack of `R` over this subcategory are, over it, the algebra maps out of `R`: both form left
fibrations with the identity of `R` as a strongly initial vertex.  For the prestack this uses
that ordinary algebras are the discrete animated algebras, so that restriction to them and to a
full subcategory of them keeps the identity point strongly initial.

## Main results

* `InfinityCat.isStronglyInitial_of_isPullback_of_full`: base change along a full monomorphism.
* `DerivedGeometry.exists_isEquivalenceOver_specPoints`: the identification of the points.
-/

universe v w u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet Limits
  AlgebraicGeometry

namespace InfinityCat

/-- A base change along a monomorphism whose image holds every simplex with vertices in it
reflects strongly initial vertices. -/
theorem isStronglyInitial_of_isPullback_of_full {X' X N M : SSet.{u}} {t : X' ⟶ X} {b : X' ⟶ N}
    {p : X ⟶ M} {g : N ⟶ M} (sq : IsPullback t b p g) [Mono g]
    (hg : ∀ (n : SimplexCategoryᵒᵖ) (σ : M.obj n),
      (∀ i, vertexOf σ i ∈ Set.range (g.app (op ⦋0⦌))) → σ ∈ Set.range (g.app n))
    {x : X' _⦋0⦌} (hx : IsStronglyInitial (t.app _ x)) : IsStronglyInitial x := by
  intro n σ hσ
  obtain ⟨τ, hτ⟩ := hx n (σ ≫ t) (congrArg (t.app _) hσ)
  have hv : ∀ i, vertexOf (SSet.yonedaEquiv (τ ≫ p)) i ∈ Set.range (g.app (op ⦋0⦌)) := fun i => by
    refine ⟨b.app _ (σ.app _ (boundaryVertex n i)), ?_⟩
    refine ((ConcreteCategory.congr_hom (NatTrans.congr_app sq.w _)
      (σ.app _ (boundaryVertex n i))).symm.trans ?_)
    change p.app _ ((σ ≫ t).app _ (boundaryVertex n i)) = _
    rw [← hτ, SSet.yonedaEquiv_comp, vertexOf_app]
    refine congrArg (p.app _) ?_
    exact NatTrans.naturality_apply τ (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ i).op
      (stdSimplex.objEquiv.symm (𝟙 _))
  obtain ⟨z, hz⟩ := hg _ _ hv
  have hzp : SSet.yonedaEquiv.symm z ≫ g = τ ≫ p := SSet.yonedaEquiv.injective (by
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, hz])
  refine ⟨sq.lift τ (SSet.yonedaEquiv.symm z) hzp.symm, sq.hom_ext ?_ ?_⟩
  · rw [Category.assoc, sq.lift_fst, hτ]
  · rw [Category.assoc, sq.lift_snd, ← cancel_mono g, Category.assoc, hzp, Category.assoc,
      ← sq.w, reassoc_of% hτ]

end InfinityCat

namespace CategoryTheory

variable {C : Type u} [Category.{v} C] (P : ObjectProperty C)

/-- The nerve of a full subcategory is a simplicial subset. -/
instance mono_nerveMap_ι : Mono (nerveMap P.ι) := by
  have : ∀ n, Mono ((nerveMap P.ι).app n) := fun n => (mono_iff_injective _).2 fun x y h => by
    have h' : x ⋙ P.ι = y ⋙ P.ι := h
    refine CategoryTheory.Functor.ext (fun i => ObjectProperty.FullSubcategory.ext
      (congrArg (fun F : ComposableArrows C _ => F.obj i) h')) fun i j f => ?_
    apply P.ι.map_injective
    rw [Functor.map_comp, Functor.map_comp, eqToHom_map, eqToHom_map]
    exact CategoryTheory.Functor.congr_hom h' f
  exact NatTrans.mono_of_mono_app _

/-- A chain of objects of a full subcategory is a simplex of its nerve. -/
theorem mem_range_nerveMap_ι (n : SimplexCategoryᵒᵖ) (σ : (nerve C).obj n)
    (h : ∀ i, InfinityCat.vertexOf (X := nerve C) σ i ∈
      Set.range ((nerveMap P.ι).app (op ⦋0⦌))) :
    σ ∈ Set.range ((nerveMap P.ι).app n) := by
  have hP : ∀ i, P ((σ : ComposableArrows C n.unop.len).obj i) := fun i => by
    obtain ⟨w, hw⟩ := h i
    exact (congrArg (fun F : ComposableArrows C 0 => F.obj 0) hw) ▸
      ((w : ComposableArrows P.FullSubcategory 0).obj 0).2
  exact ⟨P.lift σ hP, rfl⟩

end CategoryTheory

namespace DerivedGeometry

variable {k : Type u} [CommRing k]

/-- Restrictions of a prestack along a composite form a pullback square over the first. -/
theorem exists_isPullback_restrictedPoints (Y : Prestack k) {N N' : SSet.{u + 1}} (a : N' ⟶ N)
    (g : N ⟶ animatedAlgebras k) :
    ∃ t : (Prestack.restrictedPoints Y (a ≫ g) : SSet.{u + 1}) ⟶ Prestack.restrictedPoints Y g,
      t ≫ Prestack.restrictedPoints.point Y g = Prestack.restrictedPoints.point Y (a ≫ g) ∧
        IsPullback t (Prestack.restrictedPoints.base Y (a ≫ g))
          (Prestack.restrictedPoints.base Y g) a := by
  let t := (isPullback_fibreProduct Y.proj g).lift (Prestack.restrictedPoints.point Y (a ≫ g))
    (Prestack.restrictedPoints.base Y (a ≫ g) ≫ a)
    ((isPullback_fibreProduct Y.proj (a ≫ g)).w.trans (Category.assoc _ _ _).symm)
  have ht : t ≫ Prestack.restrictedPoints.point Y g = Prestack.restrictedPoints.point Y (a ≫ g) :=
    IsPullback.lift_fst _ _ _ _
  have ht' : t ≫ Prestack.restrictedPoints.base Y g =
      Prestack.restrictedPoints.base Y (a ≫ g) ≫ a := IsPullback.lift_snd _ _ _ _
  exact ⟨t, ht, IsPullback.of_right
    ((congrArg (fun φ => IsPullback φ (Prestack.restrictedPoints.base Y (a ≫ g)) Y.proj (a ≫ g))
      ht).mpr (isPullback_fibreProduct Y.proj (a ≫ g))) ht' (isPullback_fibreProduct Y.proj g)⟩

/-- A point of a prestack restricted along a composite with an equivalence followed by a full
subcomplex is strongly initial if it is so among all points. -/
theorem isStronglyInitial_restrictedPoints {Y : Prestack k} {N : SSet.{u + 1}}
    {P : Set ((animatedAlgebras k) _⦋0⦌)}
    {a : N ⟶ (InfinityCat.fullSubcomplex (animatedAlgebras k) P : SSet.{u + 1})}
    (ha : InfinityCat.IsEquivalence a) {g : N ⟶ animatedAlgebras k}
    (hag : a ≫ (InfinityCat.fullSubcomplex (animatedAlgebras k) P).ι = g)
    (x : (Prestack.restrictedPoints Y g : SSet.{u + 1}) _⦋0⦌)
    (hx : InfinityCat.IsStronglyInitial ((Prestack.restrictedPoints.point Y g).app _ x)) :
    InfinityCat.IsStronglyInitial x := by
  subst hag
  have := animatedAlgebras.quasicategory k
  obtain ⟨t, ht, sq⟩ := exists_isPullback_restrictedPoints Y a
    (InfinityCat.fullSubcomplex (animatedAlgebras k) P).ι
  have sq₀ : IsPullback (Prestack.restrictedPoints.point Y _) _ Y.proj _ :=
    isPullback_fibreProduct Y.proj (InfinityCat.fullSubcomplex (animatedAlgebras k) P).ι
  have hp : SSet.leftFibrations (Prestack.restrictedPoints.base Y
      (InfinityCat.fullSubcomplex (animatedAlgebras k) P).ι) :=
    MorphismProperty.of_isPullback (P := leftHornInclusions.rlp) sq₀ Y.property
  obtain ⟨_, _, g', -, hg'⟩ := id ha
  have hte := ((leftFibrations.isCoCartesianFibration hp).exists_isEquivalence_lift_of_isPullback
    sq ha hg'.symm).1
  refine hte.isStronglyInitial_of_app (InfinityCat.isStronglyInitial_of_isPullback_of_full sq₀
    (fun n σ h => ⟨⟨σ, fun v => ?_⟩, rfl⟩) ?_)
  · obtain ⟨w, hw⟩ := h (v.toOrderHom 0)
    have hv : InfinityCat.vertexOf σ (v.toOrderHom 0) = (animatedAlgebras k).map v.op σ := by
      unfold InfinityCat.vertexOf
      rw [← SimplexCategory.eq_const_of_zero v]
    have hvw : (animatedAlgebras k).map v.op σ = w.1 := hv.symm.trans hw.symm
    exact Set.mem_of_eq_of_mem hvw ((InfinityCat.vertex_mem_fullSubcomplex_iff _).1 w.2)
  · exact (congrArg InfinityCat.IsStronglyInitial
      (ConcreteCategory.congr_hom (NatTrans.congr_app ht (op ⦋0⦌)) x)).mpr hx

/-- The point of an affine prestack given by its identity, over the discrete animated algebras,
is strongly initial among the points over them. -/
theorem isStronglyInitial_specPoint {R : CommAlgCat.{u} k}
    (x : (Prestack.restrictedPoints (Prestack.Spec ((animatedAlgebras.ofAlgebraFunctor k).app
        (op ⦋0⦌) (ComposableArrows.mk₀ R))) (animatedAlgebras.ofAlgebraFunctor k) :
          SSet.{u + 1}) _⦋0⦌)
    (hx : (Prestack.restrictedPoints.point _ _).app _ x =
      Prestack.Spec.identityPoint ((animatedAlgebras.ofAlgebraFunctor k).app
        (op ⦋0⦌) (ComposableArrows.mk₀ R))) :
    InfinityCat.IsStronglyInitial x :=
  have := animatedAlgebras.quasicategory k
  isStronglyInitial_restrictedPoints (animatedAlgebras.isEquivalence_ofAlgebraToDiscrete k)
    (Subcomplex.lift_ι _ _) x
    ((congrArg InfinityCat.IsStronglyInitial hx).mpr
      (InfinityCat.HomInitial.isStronglyInitial_identity _))

variable {P : ObjectProperty (CommAlgCat.{u} k)}

/-- A point over an object of a full subcategory of algebras that is strongly initial among all
points is strongly initial among those over the subcategory. -/
theorem isStronglyInitial_restrictedPoints_full {Y : Prestack k}
    {x : (Prestack.restrictedPoints Y
      (nerveMap P.ι ≫ animatedAlgebras.ofAlgebraFunctor k) : SSet.{u + 1}) _⦋0⦌}
    (hx : InfinityCat.IsStronglyInitial ((Prestack.restrictedPoints.point _ _).app _ x)) :
    InfinityCat.IsStronglyInitial x := by
  have := animatedAlgebras.quasicategory k
  obtain ⟨t, ht, sq⟩ := exists_isPullback_restrictedPoints Y (nerveMap P.ι)
    (animatedAlgebras.ofAlgebraFunctor k)
  refine InfinityCat.isStronglyInitial_of_isPullback_of_full sq (mem_range_nerveMap_ι P)
    (isStronglyInitial_restrictedPoints (animatedAlgebras.isEquivalence_ofAlgebraToDiscrete k)
      (Subcomplex.lift_ι _ _) _ ?_)
  exact (congrArg InfinityCat.IsStronglyInitial
    (ConcreteCategory.congr_hom (NatTrans.congr_app ht (op ⦋0⦌)) x)).mpr hx

/-- The nerve of a category of elements of a functor to small sets is a left fibration. -/
theorem leftFibrations_nerveMap_π_small {C : Type (u + 1)} [Category.{u} C] (G : C ⥤ Type u) :
    SSet.leftFibrations (nerveMap (CategoryOfElements.π G) :
      (nerve G.Elements : SSet.{u + 1}) ⟶ nerve C) := by
  let G' := G ⋙ uliftFunctor.{u + 1}
  let a : G.Elements ⥤ G'.Elements :=
    { obj x := ⟨x.1, ⟨x.2⟩⟩
      map f := CategoryOfElements.homMk _ _ f.val (ULift.ext _ _ f.2) }
  let b : G'.Elements ⥤ G.Elements :=
    { obj x := ⟨x.1, x.2.down⟩
      map f := CategoryOfElements.homMk _ _ f.val (congrArg ULift.down f.2) }
  let i : (nerve G.Elements : SSet.{u + 1}) ≅ nerve G'.Elements :=
    { hom := nerveMap a
      inv := nerveMap b
      hom_inv_id := rfl
      inv_hom_id := rfl }
  exact (MorphismProperty.arrow_mk_iso_iff leftHornInclusions.rlp
    (Arrow.isoMk i (Iso.refl _) rfl : Arrow.mk (nerveMap (CategoryOfElements.π G) :
      (nerve G.Elements : SSet.{u + 1}) ⟶ nerve C) ≅
      Arrow.mk (nerveMap (CategoryOfElements.π G')))).2
    (InfinityCat.leftFibrations_nerveMap_π G')

/-- The algebra maps out of an object, as the points of its spectrum over the subcategory. -/
noncomputable abbrev specPointsFunctor (R : P.FullSubcategory) : P.FullSubcategory ⥤ Type u :=
  P.ι ⋙ (Scheme.schemePoints (CommRingCat.of k)).obj
    ((algSpec (CommRingCat.of k)).obj (op R.obj))

/-- The identity of an object, as a vertex of the points of its spectrum. -/
noncomputable abbrev specIdentityVertex (R : P.FullSubcategory) :
    (nerve (specPointsFunctor R).Elements : SSet.{u + 1}) _⦋0⦌ :=
  ComposableArrows.mk₀ (Functor.elementsMk (specPointsFunctor R) R (𝟙 _))

/-- The identity is strongly initial among the points of an affine scheme of an object over the
subcategory. -/
theorem isStronglyInitial_specIdentityVertex (R : P.FullSubcategory) :
    InfinityCat.IsStronglyInitial (specIdentityVertex R) := by
  let F := specPointsFunctor R
  let hf := algSpec.fullyFaithful (R := CommRingCat.of k)
  have h : IsInitial (Functor.elementsMk F R (𝟙 _) : F.Elements) := IsInitial.ofUniqueHom
    (fun z => CategoryOfElements.homMk _ _ (ObjectProperty.homMk (hf.preimage z.2).unop)
      ((Category.comp_id _).trans (hf.map_preimage z.2)))
    fun z g => CategoryOfElements.ext _ _ _ (P.ι.map_injective
      (Quiver.Hom.op_inj (hf.map_injective
        (((Category.comp_id _).symm.trans g.2).trans (hf.map_preimage z.2).symm))))
  exact InfinityCat.nerve_boundary_extension_of_isInitial h

/-- A prestack with a strongly initial point over an object `R` of a full subcategory of algebras
has over the subcategory the maps out of `R` as its points. -/
theorem exists_isEquivalenceOver_of_isStronglyInitial {Y : Prestack k} (R : P.FullSubcategory)
    (x : (Prestack.restrictedPoints Y
      (nerveMap P.ι ≫ animatedAlgebras.ofAlgebraFunctor k) : SSet.{u + 1}) _⦋0⦌)
    (hx : InfinityCat.IsStronglyInitial ((Prestack.restrictedPoints.point _ _).app _ x))
    (hv : (Prestack.restrictedPoints.base _ _).app _ x = ComposableArrows.mk₀ R) :
    ∃ e : (Prestack.restrictedPoints Y
        (nerveMap P.ι ≫ animatedAlgebras.ofAlgebraFunctor k) : SSet.{u + 1}) ⟶
          nerve (specPointsFunctor R).Elements,
      InfinityCat.IsEquivalence e ∧
      InfinityCat.IsEquivalenceOver (Prestack.restrictedPoints.base _ _)
        (nerveMap (CategoryOfElements.π (specPointsFunctor R))) e ∧
      e.app _ x = specIdentityVertex R := by
  have hp : SSet.leftFibrations (Prestack.restrictedPoints.base Y
      (nerveMap P.ι ≫ animatedAlgebras.ofAlgebraFunctor k)) :=
    MorphismProperty.of_isPullback (P := leftHornInclusions.rlp)
      (isPullback_fibreProduct _ _) Y.property
  have hq := leftFibrations_nerveMap_π_small (specPointsFunctor R)
  have hi := isStronglyInitial_restrictedPoints_full hx
  obtain ⟨e, he, hev⟩ := hq.exists_map_of_isStronglyInitial
    (Prestack.restrictedPoints.base _
        (nerveMap P.ι ≫ animatedAlgebras.ofAlgebraFunctor k)) hi (specIdentityVertex R)
    ((ComposableArrows.ext₀ rfl :
      (nerveMap (CategoryOfElements.π (specPointsFunctor R))).app (op ⦋0⦌)
        (specIdentityVertex R) = ComposableArrows.mk₀ R).trans hv.symm)
  have h := SSet.leftFibrations.isEquivalence_of_isStronglyInitial hp hq e he hi
    ((congrArg InfinityCat.IsStronglyInitial hev).mpr (isStronglyInitial_specIdentityVertex R))
  exact ⟨e, h, h.isEquivalenceOver (leftFibrations.isCoCartesianFibration hp)
    (leftFibrations.isCoCartesianFibration hq) he, hev⟩

/-- Over a full subcategory of algebras the points of the affine prestack of an object `R` are the
maps out of `R`, the identity point corresponding to the identity. -/
theorem exists_isEquivalenceOver_specPoints (R : P.FullSubcategory)
    (x : (Prestack.restrictedPoints (Prestack.Spec
      ((nerveMap P.ι ≫ animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌)
      (ComposableArrows.mk₀ R)))
          (nerveMap P.ι ≫ animatedAlgebras.ofAlgebraFunctor k) : SSet.{u + 1}) _⦋0⦌)
    (hx : (Prestack.restrictedPoints.point _ _).app _ x =
      Prestack.Spec.identityPoint ((nerveMap P.ι ≫ animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌)
        (ComposableArrows.mk₀ R)))
    (hv : (Prestack.restrictedPoints.base _ _).app _ x = ComposableArrows.mk₀ R) :
    ∃ e : (Prestack.restrictedPoints (Prestack.Spec
        ((nerveMap P.ι ≫ animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌)
        (ComposableArrows.mk₀ R)))
            (nerveMap P.ι ≫ animatedAlgebras.ofAlgebraFunctor k) : SSet.{u + 1}) ⟶
          nerve (specPointsFunctor R).Elements,
      InfinityCat.IsEquivalence e ∧
      InfinityCat.IsEquivalenceOver (Prestack.restrictedPoints.base _ _)
        (nerveMap (CategoryOfElements.π (specPointsFunctor R))) e ∧
      e.app _ x = specIdentityVertex R :=
  have := animatedAlgebras.quasicategory k
  exists_isEquivalenceOver_of_isStronglyInitial R x ((congrArg InfinityCat.IsStronglyInitial hx).mpr
    (InfinityCat.HomInitial.isStronglyInitial_identity _)) hv

end DerivedGeometry
