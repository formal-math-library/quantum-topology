import Canon.Bridge.Proofs.InfinityCat.Presheaves.CorepresentedTotals
import Canon.Lemmas.DerivedGeometry.AnimatedDG.PiZeroAdjunction
import Canon.Lemmas.DerivedGeometry.ClosedSupport.Points
import Canon.Lemmas.DerivedGeometry.SpecRestrictedPoints
import Canon.Lemmas.DerivedGeometry.ToDeRham
import Canon.Lemmas.InfinityCat.CylinderNerve
import Canon.Lemmas.InfinityCat.AdjunctionUnit
import Canon.Lemmas.InfinityCat.ElementsMapExt

/-!
# The scheme underlying an affine prestack

The points of `Spec A` on ordinary algebras have a strongly initial vertex over `π₀ A`, the unit
of the components.  So `Spec (π₀ A)` underlies `Spec A`, and a map of affine prestacks has as map
of underlying schemes the value at this vertex.

## Main results

* `DerivedGeometry.exists_isStronglyInitial_classicalPoints_spec`
* `DerivedGeometry.exists_isUnderlyingScheme_of_isStronglyInitial`
* `DerivedGeometry.exists_isUnderlyingMap_of_isStronglyInitial`
* `DerivedGeometry.exists_hom_spec_of_algSpec_hom`
-/

universe u

open CategoryTheory Simplicial Opposite SSet InfinityCat AlgebraicGeometry MonoidalCategory
  CartesianMonoidalCategory

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [CommRing k]

/-- The identity of an algebra, as a point of its spectrum over it. -/
abbrev algSpecIdentity (R : CommAlgCat.{u} k) :
    (schemePointsNerve ((algSpec (CommRingCat.of k)).obj (op R))) _⦋0⦌ :=
  ComposableArrows.mk₀ (Functor.elementsMk
    ((Scheme.schemePoints (CommRingCat.of k)).obj ((algSpec (CommRingCat.of k)).obj (op R))) R
    (𝟙 _))

/-- The identity of an algebra is strongly initial among the points of its spectrum. -/
theorem isStronglyInitial_algSpecIdentity (R : CommAlgCat.{u} k) :
    InfinityCat.IsStronglyInitial (algSpecIdentity R) := by
  let F := (Scheme.schemePoints (CommRingCat.of k)).obj ((algSpec (CommRingCat.of k)).obj (op R))
  let hf := algSpec.fullyFaithful (R := CommRingCat.of k)
  have h : Limits.IsInitial (Functor.elementsMk F R (𝟙 _) : F.Elements) :=
    Limits.IsInitial.ofUniqueHom
      (fun z => CategoryOfElements.homMk _ _ (hf.preimage z.2).unop
        ((Category.comp_id _).trans (hf.map_preimage z.2)))
      fun z g => CategoryOfElements.ext _ _ _ (Quiver.Hom.op_inj (hf.map_injective
        (((Category.comp_id _).symm.trans g.2).trans (hf.map_preimage z.2).symm)))
  exact InfinityCat.nerve_boundary_extension_of_isInitial h

/-- The points on ordinary algebras of an affine prestack have a strongly initial vertex over
the components of the algebra, an arrow out of it inverted by the components. -/
theorem exists_isStronglyInitial_classicalPoints_spec (A : (animatedAlgebras k) _⦋0⦌) :
    ∃ v : (classicalPoints (Prestack.Spec A).obj).left _⦋0⦌, InfinityCat.IsStronglyInitial v ∧
      (classicalPointsAlgebra (Prestack.Spec A).obj).app _ v =
        (animatedAlgebras.piZero k).app _ A ∧
      ∃ e : SSet.Edge A ((animatedAlgebras.ofAlgebraFunctor k).app _
          ((animatedAlgebras.piZero k).app _ A)),
        IsIso (nerve.homEquiv (e.map (animatedAlgebras.piZero k))) ∧
          (homotopyEdge (altSlice.eval A) v.1.1).edge = e.edge := by
  have := animatedAlgebras.quasicategory k
  obtain ⟨adj⟩ := nonempty_adjunction_piZero k
  have hu : IsUnitTransformation (C := animatedAlgebras k)
      (D := (nerve (CommAlgCat.{u} k) : SSet.{u + 1})) (animatedAlgebras.piZero k)
      (animatedAlgebras.ofAlgebraFunctor k) adj.unit := adj.isUnitTransformation
  obtain ⟨e, hee, he⟩ := hu.2.2 A
  have hiso : IsIso (nerve.homEquiv (e.map (animatedAlgebras.piZero k))) := by
    have h : e = MapEdge.component adj.unit adj.ι₀_unit adj.ι₁_unit A := SSet.Edge.ext hee
    rw [h]
    exact animatedAlgebras.isIso_piZero_unit adj A
  have hv := underObjects.isStronglyInitial_of_isUniversalArrow he
  obtain ⟨τ, hτ, hfam⟩ :=
    underObjects.exists_isPullback_altSlice (animatedAlgebras.ofAlgebraFunctor k) A
  have hfp := isPullback_fibreProduct (Prestack.Spec A).proj (animatedAlgebras.ofAlgebraFunctor k)
  let φ := hτ.isoIsPullback _ _ hfp
  have hpt : (φ.hom.app _ (underObjects.ofEdge e)).1.1 = τ.app _ (underObjects.ofEdge e) :=
    ConcreteCategory.congr_hom (NatTrans.congr_app (hτ.isoIsPullback_hom_fst _ _ hfp) (op ⦋0⦌)) _
  refine ⟨φ.hom.app _ (underObjects.ofEdge e),
    (InfinityCat.isStronglyInitial_app_iff_of_isIso φ.hom _).2 hv,
    (ConcreteCategory.congr_hom (NatTrans.congr_app (hτ.isoIsPullback_hom_snd _ _ hfp) (op ⦋0⦌))
      _).trans (underObjects.base_ofEdge e), e, hiso, ?_⟩
  rw [hpt]
  have h : altSlice.family (SSet.const (τ.app _ (underObjects.ofEdge e)) :
      (Δ[0] : SSet.{u + 1}) ⟶ _) = snd _ _ ≫ SSet.yonedaEquiv.symm e.edge := by
    rw [← underObjects.homotopy_const_ofEdge, ← SSet.const_comp, altSlice.family_comp, hfam,
      ← underObjects.homotopy_comp, Category.comp_id]
  refine Eq.trans ?_ (SSet.yonedaEquiv_symm_app_id e.edge)
  refine Eq.trans ?_ (congrArg (fun m => m.app (op ⦋1⦌) (((Δ[0] : SSet.{u + 1}).σ 0
    (SSet.stdSimplex.obj₀Equiv.symm 0), SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u + 1}))))) h)
  exact congrArg (fun a => (altSlice.eval A).app (op ⦋1⦌) (a, SSet.yonedaEquiv (𝟙 _)))
    (congrArg (fun g => (Prestack.Spec A).points.map g (τ.app _ (underObjects.ofEdge e)))
      (Quiver.Hom.unop_inj (SimplexCategory.isTerminalZero.hom_ext _ _)))

variable {X Y : Prestack k} {R S : CommAlgCat.{u} k}

/-- A prestack whose points on ordinary algebras have a strongly initial vertex over `R` has
`Spec R` as underlying scheme, the vertex being the identity. -/
theorem exists_isUnderlyingScheme_of_isStronglyInitial
    {v : (classicalPoints X.obj).left _⦋0⦌} (hv : InfinityCat.IsStronglyInitial v)
    (hR : (classicalPointsAlgebra X.obj).app _ v = ComposableArrows.mk₀ R) :
    ∃ e, IsUnderlyingScheme X.obj ((algSpec (CommRingCat.of k)).obj (op R)) e ∧
      e.app _ v = algSpecIdentity R := by
  let X₀ := (algSpec (CommRingCat.of k)).obj (op R)
  have hq := leftFibrations_nerveMap_π_small ((Scheme.schemePoints (CommRingCat.of k)).obj X₀)
  have hp := ClosedSupport.leftFibrations_classicalPointsAlgebra X
  obtain ⟨e, he, hev⟩ := hq.exists_map_of_isStronglyInitial (classicalPointsAlgebra X.obj) hv
    (algSpecIdentity R) ((ComposableArrows.ext₀ rfl :
      (schemePointsProjection X₀).app (op ⦋0⦌) (algSpecIdentity R) =
        ComposableArrows.mk₀ R).trans hR.symm)
  exact ⟨e, ⟨he, SSet.leftFibrations.isEquivalence_of_isStronglyInitial hp hq e he hv
    ((congrArg InfinityCat.IsStronglyInitial hev).mpr (isStronglyInitial_algSpecIdentity R))⟩, hev⟩

/-- The vertices of the nerve of elements are elements. -/
theorem schemePointsNerve_vertex_eq {X₀ : Over (Spec (CommRingCat.of k))}
    (z : (schemePointsNerve X₀) _⦋0⦌) (S : CommAlgCat.{u} k)
    (hz : (schemePointsProjection X₀).app _ z = ComposableArrows.mk₀ S) :
    ∃ s : (algSpec (CommRingCat.of k)).obj (op S) ⟶ X₀,
      z = ComposableArrows.mk₀ (Functor.elementsMk
        ((Scheme.schemePoints (CommRingCat.of k)).obj X₀) S s) := by
  obtain ⟨⟨⟨S', s⟩⟩, rfl⟩ : ∃ a : ULift.{0} ((Scheme.schemePoints (CommRingCat.of k)).obj
      X₀).Elements, ComposableArrows.mk₀ a.down = z :=
    ⟨⟨z.obj 0⟩, ComposableArrows.ext₀ rfl⟩
  obtain rfl : S' = S := congrArg (fun F : ComposableArrows (CommAlgCat.{u} k) 0 => F.obj 0) hz
  exact ⟨s, rfl⟩

/-- A map between prestacks with underlying schemes, of which the source is an affine scheme
represented by a strongly initial vertex, has as underlying map the value at that vertex. -/
theorem exists_isUnderlyingMap_of_isStronglyInitial (φ : X ⟶ Y)
    {v : (classicalPoints X.obj).left _⦋0⦌} (hv : InfinityCat.IsStronglyInitial v)
    {eX : (classicalPoints X.obj).left ⟶
      schemePointsNerve ((algSpec (CommRingCat.of k)).obj (op R))}
    (hX : IsUnderlyingScheme X.obj _ eX) (hXv : eX.app _ v = algSpecIdentity R)
    {Y₀ : Over (Spec (CommRingCat.of k))}
    {eY : (classicalPoints Y.obj).left ⟶ schemePointsNerve Y₀}
    (hY : IsUnderlyingScheme Y.obj Y₀ eY) :
    ∃ s : (algSpec (CommRingCat.of k)).obj (op R) ⟶ Y₀, IsUnderlyingMap φ.hom eX eY s ∧
      eY.app _ ((classicalPointsMap φ.hom).app _ v) = ComposableArrows.mk₀ (Functor.elementsMk
        ((Scheme.schemePoints (CommRingCat.of k)).obj Y₀) R s) := by
  have hw : (classicalPointsMap φ.hom ≫ eY) ≫ schemePointsProjection Y₀ =
      classicalPointsAlgebra X.obj := by
    rw [Category.assoc, hY.1, classicalPointsMap]
    exact (Subcomplex.lift_ι_assoc _ (range_classicalPointsMap_le φ.hom) _).trans
      ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (whiskerRight_snd _ _)))
  have hR : (classicalPointsAlgebra X.obj).app _ v = ComposableArrows.mk₀ R :=
    (congrArg (fun m => m.app _ v) hX.1).symm.trans
      ((congrArg ((schemePointsProjection _).app _) hXv).trans (ComposableArrows.ext₀ rfl))
  obtain ⟨s, hs⟩ := schemePointsNerve_vertex_eq (eY.app _ ((classicalPointsMap φ.hom).app _ v)) R
    ((congrArg (fun m => m.app _ v) hw).trans hR)
  refine ⟨s, InfinityCat.elementsNerve_hom_ext_of_isStronglyInitial.{u, u + 1} _ ?_ hv ?_, hs⟩
  · rw [hw, Category.assoc]
    exact hX.1.symm
  · refine hs.trans (Eq.trans ?_
      (congrArg ((nerveMap (CategoryOfElements.map
        ((Scheme.schemePoints (CommRingCat.of k)).map s))).app _) hXv).symm)
    exact ComposableArrows.ext₀ (Sigma.ext rfl (heq_of_eq (Category.id_comp s).symm))

/-- An edge out of the vertex that underlies the identity lies over the map of algebras of the
point that it leads to. -/
theorem algSpec_map_homEquiv_of_edge {v c : (classicalPoints X.obj).left _⦋0⦌}
    {eX : (classicalPoints X.obj).left ⟶
      schemePointsNerve ((algSpec (CommRingCat.of k)).obj (op R))}
    (hX : IsUnderlyingScheme X.obj _ eX) (hXv : eX.app _ v = algSpecIdentity R)
    {s : (algSpec (CommRingCat.of k)).obj (op S) ⟶ (algSpec (CommRingCat.of k)).obj (op R)}
    (hc : eX.app _ c = ComposableArrows.mk₀ (Functor.elementsMk
      ((Scheme.schemePoints (CommRingCat.of k)).obj ((algSpec (CommRingCat.of k)).obj (op R))) S s))
    (e : SSet.Edge v c)
    (f : SSet.Edge (X := (nerve (CommAlgCat.{u} k) : SSet.{u + 1})) (ComposableArrows.mk₀ R)
      (ComposableArrows.mk₀ S))
    (hf : (classicalPointsAlgebra X.obj).app _ e.edge = f.edge) :
    (algSpec (CommRingCat.of k)).map (nerve.homEquiv f).op = s := by
  let b := (e.map eX).ofEq hXv hc
  have hb : f = b.map (schemePointsProjection _) :=
    SSet.Edge.ext (hf.symm.trans (congrArg (fun m => m.app _ e.edge) hX.1).symm)
  have h := InfinityCat.homEquiv_map_nerveMap
    (CategoryOfElements.π ((Scheme.schemePoints (CommRingCat.of k)).obj
      ((algSpec (CommRingCat.of k)).obj (op R)))) b
  subst hb
  refine Eq.trans (congrArg (fun g => (algSpec (CommRingCat.of k)).map (Quiver.Hom.op g)) h) ?_
  exact (Category.comp_id _).symm.trans (nerve.homEquiv b).property

/-- A map of schemes from an affine scheme to the underlying scheme of a prestack whose points
are generated by one vertex is underlain by a map from the spectrum of the algebra, which takes the identity to the point of
the map. -/
theorem exists_hom_spec_of_algSpec_hom
    {v : (classicalPoints X.obj).left _⦋0⦌}
    {eX : (classicalPoints X.obj).left ⟶
      schemePointsNerve ((algSpec (CommRingCat.of k)).obj (op R))}
    (hX : IsUnderlyingScheme X.obj _ eX) (hXv : eX.app _ v = algSpecIdentity R)
    (s : (algSpec (CommRingCat.of k)).obj (op S) ⟶ (algSpec (CommRingCat.of k)).obj (op R)) :
    ∃ (j : Prestack.Spec ((animatedAlgebras.ofAlgebraFunctor k).app _ (ComposableArrows.mk₀ S))
        ⟶ X) (eW : _),
      IsUnderlyingScheme (Prestack.Spec
          ((animatedAlgebras.ofAlgebraFunctor k).app _ (ComposableArrows.mk₀ S))).obj
        ((algSpec (CommRingCat.of k)).obj (op S)) eW ∧
      IsUnderlyingMap j.hom eW eX s ∧ ∃ w, w.1.1 = Prestack.Spec.identityPoint
          ((animatedAlgebras.ofAlgebraFunctor k).app _ (ComposableArrows.mk₀ S)) ∧
        eX.app (op ⦋0⦌) ((classicalPointsMap j.hom).app (op ⦋0⦌) w) =
          ComposableArrows.mk₀ (Functor.elementsMk
          ((Scheme.schemePoints (CommRingCat.of k)).obj ((algSpec (CommRingCat.of k)).obj (op R)))
            S s) := by
  let X₀ := (algSpec (CommRingCat.of k)).obj (op R)
  let F := (Scheme.schemePoints (CommRingCat.of k)).obj X₀
  have hR : (classicalPointsAlgebra X.obj).app _ v = ComposableArrows.mk₀ R :=
    (congrArg (fun m => m.app _ v) hX.1).symm.trans
      ((congrArg ((schemePointsProjection _).app _) hXv).trans (ComposableArrows.ext₀ rfl))
  obtain ⟨G, hG, hGv⟩ :=
    (ClosedSupport.leftFibrations_classicalPointsAlgebra X).exists_map_of_isStronglyInitial
      (schemePointsProjection X₀) (isStronglyInitial_algSpecIdentity R) v
      (hR.trans (ComposableArrows.ext₀ rfl))
  have hGe : G ≫ eX = 𝟙 _ := InfinityCat.elementsNerve_hom_ext_of_isStronglyInitial.{u, u + 1} F
    (by rw [Category.assoc, Category.id_comp]; exact (congrArg (G ≫ ·) hX.1).trans hG)
    (isStronglyInitial_algSpecIdentity R) ((congrArg (eX.app _) hGv).trans hXv)
  let z : (schemePointsNerve X₀) _⦋0⦌ := ComposableArrows.mk₀ (Functor.elementsMk F S s)
  let p := G.app _ z
  have hp : (classicalPointsAlgebra X.obj).app _ p = ComposableArrows.mk₀ S :=
    (congrArg (fun m => m.app _ z) hG).trans (ComposableArrows.ext₀ rfl)
  let B := (animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌) (ComposableArrows.mk₀ S)
  have hpB : X.proj.app _ p.1.1 = B :=
    p.2.trans (congrArg ((animatedAlgebras.ofAlgebraFunctor k).app _) hp)
  have := animatedAlgebras.quasicategory k
  obtain ⟨g, hg, hgv⟩ := X.property.exists_map_of_isStronglyInitial (Prestack.Spec B).proj
    (HomInitial.isStronglyInitial_identity B) p.1.1
    (hpB.trans (Prestack.Spec.proj_identityPoint B).symm)
  let j : Prestack.Spec B ⟶ X := ObjectProperty.homMk (Over.homMk g hg)
  let w : (classicalPoints (Prestack.Spec B).obj).left _⦋0⦌ :=
    ⟨(Prestack.Spec.identityPoint B, ComposableArrows.mk₀ S), Prestack.Spec.proj_identityPoint B⟩
  have hw : InfinityCat.IsStronglyInitial w := isStronglyInitial_specPoint w rfl
  obtain ⟨eW, hW, hWv⟩ := exists_isUnderlyingScheme_of_isStronglyInitial hw (R := S) rfl
  have hjw : (classicalPointsMap j.hom).app _ w = p :=
    Subtype.ext (Prod.ext hgv hp.symm)
  obtain ⟨t, ht, htv⟩ := exists_isUnderlyingMap_of_isStronglyInitial j hw hW hWv hX
  have hez : eX.app _ ((classicalPointsMap j.hom).app _ w) = z :=
    (congrArg (eX.app _) hjw).trans (congrArg (fun m => m.app _ z) hGe)
  obtain rfl : t = s := by
    have h := congrArg (fun F' : ComposableArrows F.Elements 0 => F'.obj 0)
      (htv.symm.trans hez)
    exact eq_of_heq (Sigma.ext_iff.1 h).2
  exact ⟨j, eW, hW, ht, w, rfl, hez⟩

end DerivedGeometry

end
