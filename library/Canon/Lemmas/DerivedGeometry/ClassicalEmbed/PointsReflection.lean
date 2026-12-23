import Canon.Lemmas.DerivedGeometry.ClassicalEmbed.PointsSections
import Canon.Lemmas.InfinityCat.CofinalAdjoint
import Canon.Lemmas.InfinityCat.CodiscreteNerveProduct
import Canon.Lemmas.InfinityCat.Cylinder
import Canon.Lemmas.InfinityCat.DiscreteLeftFibration
import Canon.Lemmas.InfinityCat.FullSubcomplex
import Mathlib.AlgebraicGeometry.Morphisms.Separated

/-!
# The affine points in an affine open are a reflective part of all of them

Let `U` be an affine open of a quasi-compact separated scheme `X`. An affine point `y` of `X` has
a best approximation among the points that land in `U`: its restriction to `y⁻¹U`, which is
affine because `X` is separated. This is a deformation of the affine points into the points in
`U`, stationary on them, and among the points in `U` the one of `U` itself is initial.

## Main results

* `DerivedGeometry.exists_initial_pointsIn`: the initial point in `U`.
* `DerivedGeometry.exists_deformation_pointsIn`: the deformation, with its squares.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open AlgebraicGeometry InfinityCat

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [CommRing k] {X : (qcsSchemes k).FullSubcategory}

/-- The affine points of a scheme, with their morphisms. -/
abbrev AffinePoints (X : (qcsSchemes k).FullSubcategory) :=
  ((Scheme.schemePoints (CommRingCat.of k)).obj X.obj).Elements

/-- The spectrum of the algebra of an affine point of a scheme. -/
abbrev affinePointSpec (y : AffinePoints X) : Scheme.{u} :=
  Spec (CommRingCat.of y.1)

/-- An affine point of a scheme, as a map of schemes. -/
abbrev affinePointHom (y : AffinePoints X) :
    affinePointSpec y ⟶ X.obj.left :=
  y.2.left

/-- The map of spectra of a morphism of affine points of a scheme. -/
abbrev affinePointMap {y z : AffinePoints X} (e : y ⟶ z) :
    affinePointSpec z ⟶ affinePointSpec y :=
  ((pointsToAffines X).map e).unop.hom.left

/-- An affine point of a scheme lies over the base. -/
theorem affinePointHom_comp_hom (y : AffinePoints X) :
    affinePointHom y ≫ X.obj.hom = Spec.map (CommRingCat.ofHom (algebraMap k y.1)) :=
  Over.w y.2

/-- The map of spectra of a morphism of points lies over the scheme. -/
theorem affinePointMap_comp_hom {y z : AffinePoints X}
    (e : y ⟶ z) : affinePointMap e ≫ affinePointHom y = affinePointHom z :=
  congrArg CommaMorphism.left e.2

/-- The map of spectra of an identity is the identity. -/
theorem affinePointMap_id (y : AffinePoints X) :
    affinePointMap (𝟙 y) = 𝟙 _ :=
  congrArg (fun f => f.unop.hom.left) ((pointsToAffines X).map_id y)

/-- The map of spectra of a composite is the composite of the maps. -/
theorem affinePointMap_comp {x y z : AffinePoints X}
    (e : x ⟶ y) (e' : y ⟶ z) :
    affinePointMap (e ≫ e') = affinePointMap e' ≫ affinePointMap e :=
  congrArg (fun f => f.unop.hom.left) ((pointsToAffines X).map_comp e e')

/-- A morphism of points is determined by its map of spectra. -/
theorem affinePointMap_injective {y z : AffinePoints X}
    {e e' : y ⟶ z} (h : affinePointMap e = affinePointMap e') : e = e' :=
  Subtype.ext (Quiver.Hom.op_inj (algSpec.fullyFaithful.map_injective (Over.OverMorphism.ext h)))

/-- A map of spectra over the scheme comes from a morphism of points. -/
theorem exists_affinePointMap_eq {y z : AffinePoints X}
    (g : affinePointSpec z ⟶ affinePointSpec y)
    (hg : g ≫ affinePointHom y = (affinePointHom z)) : ∃ e : y ⟶ z, affinePointMap e = g := by
  let h : (algSpec (CommRingCat.of k)).obj (op z.1) ⟶ (algSpec (CommRingCat.of k)).obj (op y.1) :=
    Over.homMk g (by
      change g ≫ Spec.map (CommRingCat.ofHom (algebraMap k y.1)) =
        Spec.map (CommRingCat.ofHom (algebraMap k z.1))
      rw [← affinePointHom_comp_hom y, ← affinePointHom_comp_hom z, ← hg, Category.assoc])
  have hm : (algSpec (CommRingCat.of k)).map (algSpec.fullyFaithful.preimage h) = h :=
    algSpec.fullyFaithful.map_preimage h
  refine ⟨⟨(algSpec.fullyFaithful.preimage h).unop, ?_⟩, congrArg CommaMorphism.left hm⟩
  exact (congrArg (· ≫ y.2) hm).trans (Over.OverMorphism.ext hg)

/-- A map from the spectrum of a ring to the scheme is an affine point of it. -/
theorem exists_affinePointHom_eq (A : CommRingCat.{u}) (f : Spec A ⟶ X.obj.left) :
    ∃ (z : AffinePoints X)
      (i : affinePointSpec z ≅ Spec A), i.hom ≫ f = (affinePointHom z) := by
  let : Algebra k A := (Spec.preimage (f ≫ X.obj.hom)).hom.toAlgebra
  exact ⟨⟨CommAlgCat.of k A, Over.homMk f (by
    change f ≫ _ = Spec.map (CommRingCat.ofHom (algebraMap k A))
    exact (Spec.map_preimage _).symm)⟩, Iso.refl _, Category.id_comp f⟩

/-- The affine points of a scheme that land in an open of it. -/
def pointsIn (X : (qcsSchemes k).FullSubcategory) (U : X.obj.left.Opens) :
    ObjectProperty (AffinePoints X) :=
  fun y => Set.range (affinePointHom y) ⊆ U

/-- The points that land in an open, as a simplicial subset of all of them. -/
abbrev pointsInNerve (X : (qcsSchemes k).FullSubcategory) (U : X.obj.left.Opens) :
    (nerve (AffinePoints X)).Subcomplex :=
  InfinityCat.fullSubcomplex _ {v | pointsIn X U (nerveEquiv v)}

variable {U : X.obj.left.Opens}

/-- What a point in the open maps to is in the open. -/
theorem pointsIn_of_hom {y z : AffinePoints X}
    (e : y ⟶ z) (hy : pointsIn X U y) : pointsIn X U z := by
  rintro _ ⟨a, rfl⟩
  rw [← affinePointMap_comp_hom e]
  exact hy ⟨affinePointMap e a, rfl⟩

/-- A point in an open that is an open immersion onto it is initial among the points in it. -/
theorem existsUnique_hom_pointsIn {u z : AffinePoints X}
    [IsOpenImmersion (affinePointHom u)] (hu : Set.range (affinePointHom u) = U)
    (hz : pointsIn X U z) :
    ∃! _e : u ⟶ z, True := by
  obtain ⟨e, he⟩ := exists_affinePointMap_eq
    (IsOpenImmersion.lift (affinePointHom u) (affinePointHom z) (hu.symm ▸ hz))
    (IsOpenImmersion.lift_fac _ _ _)
  refine ⟨e, trivial, fun e' _ => affinePointMap_injective ?_⟩
  rw [← cancel_mono (affinePointHom u), affinePointMap_comp_hom, affinePointMap_comp_hom]

/-- **The point of an affine open is initial among the points in it.** -/
theorem exists_initial_pointsIn (hU : IsAffineOpen U) :
    ∃ u : (AffinePoints X),
      pointsIn X U u ∧ IsOpenImmersion (affinePointHom u) ∧ Set.range (affinePointHom u) = U ∧
      (∀ z, pointsIn X U z → Nonempty (Unique (u ⟶ z))) ∧
      ∃ hu : nerveEquiv.symm u ∈ (pointsInNerve X U).obj (op ⦋0⦌),
        InfinityCat.IsStronglyInitial (X := (pointsInNerve X U : SSet.{u + 1}))
          ⟨nerveEquiv.symm u, hu⟩ := by
  obtain ⟨u, i, hi⟩ := exists_affinePointHom_eq _ hU.fromSpec
  have hop : IsOpenImmersion (affinePointHom u) := hi ▸ inferInstance
  have hrange : Set.range (affinePointHom u) = U := by
    rw [← hi, Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp,
      Set.range_eq_univ.2 (Scheme.Hom.surjective i.hom), Set.image_univ, hU.range_fromSpec]
  have hin : pointsIn X U u := hrange.le
  refine ⟨u, hin, hop, hrange, fun z hz => ?_,
    (vertex_mem_fullSubcomplex_iff _).2 hin, ?_⟩
  · obtain ⟨e, -, he⟩ := existsUnique_hom_pointsIn hrange hz
    exact ⟨⟨⟨e⟩, fun e' => he e' trivial⟩⟩
  have hq : IsDiscreteLeftFibration (pointsInNerve X U).ι := by
    intro n t x hx
    refine ⟨⟨t, fun v => ?_⟩, ⟨rfl, Subtype.ext hx.symm⟩, fun y hy => Subtype.ext hy.1⟩
    have h₀ : pointsIn X U (t.obj 0) := by
      have h := (vertex_mem_fullSubcomplex_iff _).1 x.2
      rw [show x.1 = vertexOf t 0 from hx] at h
      exact h
    exact pointsIn_of_hom (t.map (homOfLE (Fin.zero_le _))) h₀
  refine (hq.isStronglyInitial_iff _ u rfl).2 fun t b ht => ?_
  have hb : pointsIn X U b := by
    have h := (vertex_mem_fullSubcomplex_iff _).1 t.2
    rw [show t.1 = nerveEquiv.symm b from ht] at h
    exact h
  obtain ⟨e, -, he⟩ := existsUnique_hom_pointsIn hrange hb
  refine ⟨e, ⟨⟨ComposableArrows.mk₁ e, fun v => ?_⟩,
    rfl, Subtype.ext ?_, Subtype.ext ?_⟩,
    fun e' _ => he e' trivial⟩
  · exact pointsIn_of_hom ((ComposableArrows.mk₁ e).map (homOfLE (Fin.zero_le _))) hin
  · exact (nerve.edgeMk e).src_eq
  · exact (nerve.edgeMk e).tgt_eq.trans ht.symm

/-- Every point has a restriction to an affine open, itself when it lands there. -/
theorem exists_restrict_pointsIn (hU : IsAffineOpen U)
    (y : AffinePoints X) :
    ∃ (z : AffinePoints X) (η : y ⟶ z),
      IsOpenImmersion (affinePointMap η) ∧
      Set.range (affinePointMap η) = affinePointHom y ⁻¹' (U : Set X.obj.left) ∧
      (pointsIn X U y → ∃ h : z = y, η ≫ eqToHom h = 𝟙 y) := by
  by_cases hy : pointsIn X U y
  · refine ⟨y, 𝟙 y, ?_, ?_, fun _ => ⟨rfl, Category.id_comp _⟩⟩
    · rw [affinePointMap_id]; infer_instance
    · rw [affinePointMap_id, Set.preimage_eq_univ_iff.2 hy]
      exact Set.range_eq_univ.2 fun a => ⟨a, rfl⟩
  have : IsSeparated X.obj.hom := X.property.2
  have : IsAffineHom (affinePointHom y ≫ X.obj.hom) :=
    isAffineHom_of_isAffine _
  have : IsAffineHom (affinePointHom y) := IsAffineHom.of_comp _ X.obj.hom
  have hV := hU.preimage (affinePointHom y)
  obtain ⟨z, i, hi⟩ := exists_affinePointHom_eq _ (hV.fromSpec ≫ (affinePointHom y))
  obtain ⟨η, hη⟩ := exists_affinePointMap_eq (i.hom ≫ hV.fromSpec)
    ((Category.assoc _ _ _).trans hi)
  refine ⟨z, η, hη ▸ inferInstance, ?_, fun h => absurd h hy⟩
  rw [hη, Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp,
    Set.range_eq_univ.2 (Scheme.Hom.surjective i.hom), Set.image_univ, hV.range_fromSpec]
  rfl

/-- A morphism to a point in the open factors uniquely through the restriction. -/
theorem existsUnique_factor_pointsIn
    {y z w : AffinePoints X} (η : y ⟶ z)
    [IsOpenImmersion (affinePointMap η)]
    (hη : Set.range (affinePointMap η) = affinePointHom y ⁻¹' (U : Set X.obj.left))
    (hw : pointsIn X U w) (e : y ⟶ w) : ∃! e' : z ⟶ w, η ≫ e' = e := by
  have hr : Set.range (affinePointMap e) ⊆ Set.range (affinePointMap η) := by
    rintro _ ⟨a, rfl⟩
    rw [hη, Set.mem_preimage]
    refine hw ⟨a, ?_⟩
    rw [← affinePointMap_comp_hom e]
    rfl
  obtain ⟨e', he'⟩ := exists_affinePointMap_eq
    (IsOpenImmersion.lift (affinePointMap η) (affinePointMap e) hr)
    (by rw [← affinePointMap_comp_hom η, IsOpenImmersion.lift_fac_assoc,
      affinePointMap_comp_hom])
  refine ⟨e', affinePointMap_injective ?_, fun e'' he'' => affinePointMap_injective ?_⟩
  · rw [affinePointMap_comp, he', IsOpenImmersion.lift_fac]
  · rw [he']
    exact IsOpenImmersion.lift_uniq _ _ hr _ (by rw [← affinePointMap_comp, he''])

/-- **The deformation of the affine points into those in an affine open.** The track of a point
`y` is its restriction to `y⁻¹U`, the base change of the point of `U`. -/
theorem exists_deformation_pointsIn (hU : IsAffineOpen U)
    (u : AffinePoints X)
    [IsOpenImmersion (affinePointHom u)] (hu : Set.range (affinePointHom u) = U) :
    ∃ (r : nerve (AffinePoints X) ⟶
        (pointsInNerve X U : SSet.{u + 1}))
      (H : Δ[1] ⊗ nerve (AffinePoints X) ⟶
        nerve (AffinePoints X)),
      lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫ H = 𝟙 _ ∧
      lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 _) ≫ H =
        r ≫ (pointsInNerve X U).ι ∧
      Δ[1] ◁ (pointsInNerve X U).ι ≫ H = snd _ _ ≫ (pointsInNerve X U).ι ∧
      (∀ s, (nerve (AffinePoints X)).IsInvertibleEdge
        (SSet.yonedaEquiv (lift (𝟙 Δ[1]) (SSet.const s) ≫
          H ≫ r ≫ (pointsInNerve X U).ι))) ∧
      ∀ y, ∃ (z : AffinePoints X) (η : y ⟶ z)
        (g : u ⟶ z), pointsIn X U z ∧
          SSet.yonedaEquiv (lift (𝟙 Δ[1]) (SSet.const (nerveEquiv.symm y)) ≫ H) =
            ComposableArrows.mk₁ η ∧
          IsPullback (affinePointMap η) (affinePointMap g) (affinePointHom y)
            (affinePointHom u) ∧
          IsOpenImmersion (affinePointMap η) ∧ IsAffineHom (affinePointMap η) := by
  choose z η hop hrange hid using exists_restrict_pointsIn (X := X) hU
  have hin : ∀ y, pointsIn X U (z y) := fun y => by
    rintro _ ⟨a, rfl⟩
    rw [← affinePointMap_comp_hom (η y)]
    have h : affinePointMap (η y) a ∈ affinePointHom y ⁻¹' (U : Set X.obj.left) :=
      hrange y ▸ ⟨a, rfl⟩
    exact h
  have hfac : ∀ {y w} (e : y ⟶ w), pointsIn X U w → ∃! e' : z y ⟶ w, η y ≫ e' = e :=
    fun {y w} e hw => have := hop y; existsUnique_factor_pointsIn (η y) (hrange y) hw e
  have huniq : ∀ {y w} (f f' : z y ⟶ w), pointsIn X U w →
      η y ≫ f = η y ≫ f' → f = f' :=
    fun f f' hw h => (hfac _ hw).unique h rfl
  choose F hF using fun {y w} (e : y ⟶ w) => (hfac (e ≫ η w) (hin w)).exists
  let R : (AffinePoints X) ⥤
      (AffinePoints X) :=
    { obj := z
      map := fun e => F e
      map_id := fun y => huniq _ _ (hin y) (by rw [hF, Category.id_comp, Category.comp_id])
      map_comp := fun e e' => huniq _ _ (hin _) (by
        rw [hF, ← Category.assoc (η _), hF]
        simp only [Category.assoc, hF]) }
  let α : 𝟭 _ ⟶ R := { app := η, naturality := fun _ _ e => (hF e).symm }
  have hiso : ∀ y, pointsIn X U y → IsIso (η y) := fun y hy => by
    obtain ⟨h, he⟩ := hid y hy
    rw [show η y = eqToHom h.symm from by
      rw [← cancel_mono (eqToHom h), he, eqToHom_trans, eqToHom_refl]]
    infer_instance
  have hRη : ∀ y, IsIso (R.map (η y)) := fun y => by
    have : IsIso (η (z y)) := hiso _ (hin y)
    rw [show R.map (η y) = η (z y) from huniq _ _ (hin _) (hF (η y))]
    infer_instance
  let rr := Subcomplex.lift (nerveMap R)
    (range_le_fullSubcomplex (P := {v | pointsIn X U (nerveEquiv v)}) _ fun v => hin (nerveEquiv v))
  refine ⟨rr, (β_ _ _).hom ≫ InfinityCat.nerveHomotopy α,
    ?_, ?_, ?_, fun s => ?_, fun y => ?_⟩
  · rw [← Category.assoc, show lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫
      (β_ Δ[1] (nerve (AffinePoints X))).hom = ι₀ from
        CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp)]
    exact ι₀_nerveHomotopy α
  · rw [Subcomplex.lift_ι, ← Category.assoc,
      show lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 _) ≫
      (β_ Δ[1] (nerve (AffinePoints X))).hom = ι₁ from
        CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp)]
    exact ι₁_nerveHomotopy α
  · let J : (pointsIn X U).FullSubcategory ⥤ _ := (pointsIn X U).ι
    have hJ : J ⋙ R = J := CategoryTheory.Functor.ext
        (fun a => (hid _ a.property).choose) fun a b f => by
      obtain ⟨h, he⟩ := hid _ a.property
      obtain ⟨h', he'⟩ := hid _ b.property
      refine huniq _ _ (hin _) ?_
      change η a.obj ≫ F f.hom = η a.obj ≫ eqToHom h ≫ f.hom ≫ eqToHom h'.symm
      rw [hF, ← Category.assoc (η a.obj), he, Category.id_comp,
        show η b.obj = eqToHom h'.symm from by
          rw [← cancel_mono (eqToHom h'), he', eqToHom_trans, eqToHom_refl]]
    have hα : J.whiskerLeft α = eqToHom hJ.symm := by
      refine NatTrans.ext (funext fun a => ?_)
      obtain ⟨h, he⟩ := hid _ a.property
      rw [eqToHom_app, ← cancel_mono (eqToHom h), eqToHom_trans, eqToHom_refl]
      exact he
    have key : nerveMap J ▷ Δ[1] ≫ InfinityCat.nerveHomotopy α = fst _ _ ≫ nerveMap J := by
      rw [whiskerRight_nerveMap_comp_nerveHomotopy, hα]
      have hgen : ∀ (G : (pointsIn X U).FullSubcategory ⥤ _) (h : J = G),
          InfinityCat.nerveHomotopy (eqToHom h) = fst _ _ ≫ nerveMap J := by
        rintro _ rfl
        exact nerveHomotopy_id J
      exact hgen _ hJ.symm
    ext n ⟨t, σ⟩
    let σ' : (nerve (pointsIn X U).FullSubcategory).obj n :=
      (pointsIn X U).lift σ.1 fun i => σ.2 (SimplexCategory.const _ _ i)
    have hn := NatTrans.congr_app key n
    exact congrArg (fun f => f ((σ', t) : (nerve (pointsIn X U).FullSubcategory).obj n × _)) hn
  · obtain ⟨y, rfl⟩ := nerveEquiv.symm.surjective s
    have e : SSet.yonedaEquiv (lift (𝟙 Δ[1]) (SSet.const (nerveEquiv.symm y)) ≫
        ((β_ _ _).hom ≫ InfinityCat.nerveHomotopy α) ≫ rr ≫ (pointsInNerve X U).ι) =
          ComposableArrows.mk₁ (R.map (η y)) := by
      rw [Subcomplex.lift_ι, ← Category.assoc, SSet.yonedaEquiv_comp, lift_braiding_hom_assoc,
        component_nerveHomotopy α y]
      exact nerveMap_app_mk₁ R (η y)
    rw [e]
    have := hRη y
    exact isInvertibleEdge_nerve_mk₁ _
  · have := hop y
    obtain ⟨g, -, -⟩ := existsUnique_hom_pointsIn hu (hin y)
    refine ⟨z y, η y, g, hin y, ?_, ?_, hop y, inferInstance⟩
    · rw [lift_braiding_hom_assoc]
      exact component_nerveHomotopy α y
    · refine (IsOpenImmersion.isPullback (affinePointMap g) (affinePointMap (η y))
        (affinePointHom u) (affinePointHom y)
        ?_ ?_).flip
      · rw [affinePointMap_comp_hom, affinePointMap_comp_hom]
      · refine TopologicalSpace.Opens.ext ?_
        change affinePointHom y ⁻¹' Set.range (affinePointHom u) =
          Set.range (affinePointMap (η y))
        rw [hrange, hu]

end DerivedGeometry
