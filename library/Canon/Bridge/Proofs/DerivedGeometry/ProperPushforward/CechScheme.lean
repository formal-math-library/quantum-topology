import Canon.Bridge.Proofs.DerivedGeometry.AnimatedEquivalence
import Canon.Bridge.Proofs.DerivedGeometry.ProperPushforward.CechSystem
import Canon.Bridge.Proofs.DerivedGeometry.ProperPushforward.ChartPoints
import Canon.DerivedGeometry.SchemeAlmostFiniteType
import Canon.Lemmas.AlgebraicGeometry.AffineChartSections
import Canon.Lemmas.ClassicalLanglands.Coherent.Cech.Sections
import Canon.Lemmas.DerivedGeometry.SmoothDescent.DGPointRing
import Canon.Lemmas.DerivedGeometry.UnderlyingScheme.OpenRanges
import Canon.Lemmas.DerivedGeometry.UnderlyingScheme.PointFunctionMap

/-!
# The affine cover under a Čech system

For a proper map `f : X ⟶ Y` and an affine open of `Y` with algebra `R`, the preimage in the
underlying scheme of `X` is proper over `H₀(R)`.  The initial points of the intersections of an
affine cover give an affine open cover of it whose rings are `H₀` of the algebras of the points,
compatibly with restriction and with the maps from `H₀(R)`.

## Main results

* `DerivedGeometry.Prestack.exists_cechScheme`.
-/

universe u

open CategoryTheory Simplicial Opposite SSet InfinityCat AlgebraicGeometry

noncomputable section

namespace AlgebraicGeometry

/-- An open subscheme that is the image of a chart has the functions of the chart. -/
theorem exists_ringEquiv_of_opensRange {X : Scheme.{u}} {P : CommRingCat.{u}} (c : Spec P ⟶ X)
    [IsOpenImmersion c] {O : X.Opens} (hO : O = c.opensRange) :
    ∃ ψ : P ≃+* Γ(X, O), ∀ a, ψ a =
      X.presheaf.map (eqToHom hO).op ((chartSections c).hom a) := by
  subst hO
  exact ⟨(chartSections c).commRingCatIsoToRingEquiv, fun a => by simp; rfl⟩

/-- Restriction between the images of charts is the map of their rings. -/
theorem chartSections_res {X : Scheme.{u}} {P Q : CommRingCat.{u}} (c : Spec P ⟶ X)
    [IsOpenImmersion c] (c' : Spec Q ⟶ X) [IsOpenImmersion c'] {θ : P ⟶ Q}
    (h : c' = Spec.map θ ≫ c) {O O' : X.Opens} (hO : O = c.opensRange) (hO' : O' = c'.opensRange)
    (hle : O' ≤ O) (a : P) :
    X.presheaf.map (homOfLE hle).op (X.presheaf.map (eqToHom hO).op ((chartSections c).hom a)) =
      X.presheaf.map (eqToHom hO').op ((chartSections c').hom (θ a)) := by
  subst hO hO'
  have hn := chartSections_naturality c (f := 𝟙 X) (θ := θ) ((Category.comp_id c').trans h)
  rw [Scheme.Hom.appLE, Scheme.Hom.id_app] at hn
  erw [Category.id_comp] at hn
  simp only [eqToHom_refl, op_id, CategoryTheory.Functor.map_id, CommRingCat.id_apply]
  exact congrArg (fun m : P ⟶ Γ(X, c'.opensRange) => m.hom a) hn

/-- Elements of the base on the image of a chart. -/
theorem baseToSections_eq_chartSections {X : Scheme.{u}} {A P : CommRingCat.{u}}
    (g : X ⟶ Spec A) (c : Spec P ⟶ X) [IsOpenImmersion c] {θ : A ⟶ P}
    (h : c ≫ g = Spec.map θ) {O : X.Opens} (hO : O = c.opensRange) (a : A) :
    Scheme.Modules.baseToSections g O a =
      X.presheaf.map (eqToHom hO).op ((chartSections c).hom (θ a)) := by
  subst hO
  have : IsIso (c.appLE c.opensRange ⊤ (le_preimage_opensRange c)) := by
    rw [← (Iso.inv_comp_eq _).2 (chartSections_appLE c).symm]
    infer_instance
  have key : Scheme.Modules.baseToSections g c.opensRange = θ ≫ (chartSections c).hom := by
    rw [← cancel_mono (c.appLE c.opensRange ⊤ (le_preimage_opensRange c)), Category.assoc,
      chartSections_appLE, Scheme.ΓSpecIso_inv_naturality, Scheme.Modules.baseToSections,
      Category.assoc, Category.assoc, Scheme.Hom.map_appLE]
    congr 1
    rw [← h, Scheme.Hom.comp_appTop]
    congr 1
  simp only [eqToHom_refl, op_id, CategoryTheory.Functor.map_id, CommRingCat.id_apply]
  exact congrArg (fun m : A ⟶ Γ(X, c.opensRange) => m.hom a) key

/-- An isomorphism before a map keeps its image. -/
theorem range_iso_comp {A B C : Scheme.{u}} (i : A ⟶ B) [IsIso i] (m : B ⟶ C) :
    Set.range (i ≫ m) = Set.range m := by
  refine (Set.range_comp m i).trans ?_
  rw [(Scheme.Hom.surjective i).range_eq, Set.image_univ]

/-- Two factorisations of a map of rings give one map of spectra. -/
theorem specMap_comp_congr {A B B' C : CommRingCat.{u}} {a : B ⟶ A} {b : C ⟶ B} {a' : B' ⟶ A}
    {b' : C ⟶ B'} (h : b ≫ a = b' ≫ a') {Z : Scheme.{u}} (m : Spec C ⟶ Z) :
    Spec.map a ≫ Spec.map b ≫ m = Spec.map a' ≫ Spec.map b' ≫ m := by
  rw [← Category.assoc, ← Category.assoc, ← Spec.map_comp, ← Spec.map_comp, h]

/-- A factorisation of a map of rings gives one of its map of spectra. -/
theorem specMap_comp_eq {A B C : CommRingCat.{u}} {a : B ⟶ A} {b : C ⟶ B} {c : C ⟶ A}
    (h : b ≫ a = c) {Z Z' : Scheme.{u}} (m : Spec C ⟶ Z) (n : Z ⟶ Z') :
    Spec.map a ≫ Spec.map b ≫ m ≫ n = (Spec.map c ≫ m) ≫ n := by
  rw [← h, Spec.map_comp, Category.assoc, Category.assoc]

/-- A composite of maps of algebras, as maps of rings. -/
theorem ofHom_comp_eq {K A B C : Type u} [CommRing K] [CommRing A] [Algebra K A] [CommRing B]
    [Algebra K B] [CommRing C] [Algebra K C] (g : A →ₐ[K] B) (g' : B ≃ₐ[K] C) (c : A ≃ₐ[K] C)
    (h : ∀ x, g' (g x) = c x) :
    CommRingCat.ofHom g.toRingHom ≫ CommRingCat.ofHom g'.toAlgHom.toRingHom =
      CommRingCat.ofHom c.toAlgHom.toRingHom :=
  CommRingCat.hom_ext (RingHom.ext h)

end AlgebraicGeometry

namespace DerivedGeometry.Prestack

variable {k : Type u} [Field k] [CharZero k] {X Y : Prestack k}

omit [CharZero k] in
/-- A map of algebras before a map of schemes over the base, on underlying schemes. -/
theorem algSpec_map_comp_left {A B : CommAlgCat.{u} k} (g : A ⟶ B)
    {Z : Over (AlgebraicGeometry.Spec (CommRingCat.of k))}
    (m : (algSpec (CommRingCat.of k)).obj (op A) ⟶ Z) :
    ((algSpec (CommRingCat.of k)).map g.op ≫ m).left =
      Spec.map (CommRingCat.ofHom g.hom.toRingHom) ≫ m.left :=
  rfl

/-- The rings of a dg point and of its image are identified compatibly. -/
theorem eqToHom_pointRingEquiv (f : X ⟶ Y) (v : (dgPoints X : SSet.{u + 1}) _⦋0⦌)
    (x : (algebraOf ((dgPoints.algebra X).app _ v)).1.zeroHomology) :
    (eqToHom (pointRing_map f v.1.1)).hom
        (dgPoints.pointRingEquiv ((dgPointsMap f).app _ v) x) =
      dgPoints.pointRingEquiv v x := by
  obtain ⟨a, rfl⟩ : ∃ a, CommDGAlgCat.toZeroHomology _ a = x := Ideal.Quotient.mk_surjective x
  exact eq_of_heq ((eqToHom_apply_heq _ _).trans
    ((dgPoints.piZeroEquiv_heq ((dgPointsMap f).app _ v) a).trans
      (dgPoints.piZeroEquiv_heq v a).symm))

/-- The map of spectra to the scheme of a point function at a dg point. -/
abbrev dgPointHom {Z : Prestack k} {Z₀ : Over (AlgebraicGeometry.Spec (CommRingCat.of k))}
    (s : ∀ x, (algSpec (CommRingCat.of k)).obj
      (op (pointRing (animatedAlgebras.piZero k) Z.proj x)) ⟶ Z₀)
    (v : (dgPoints Z : SSet.{u + 1}) _⦋0⦌) :
    AlgebraicGeometry.Spec (CommRingCat.of
        (algebraOf ((dgPoints.algebra Z).app _ v)).1.zeroHomology) ⟶ Z₀.left :=
  Spec.map (CommRingCat.ofHom (dgPoints.pointRingEquiv v).symm.toAlgHom.toRingHom) ≫ (s v.1.1).left

/-- It is natural in maps of dg points. -/
theorem dgPointHom_edge {Z : Prestack k} {Z₀ : Over (AlgebraicGeometry.Spec (CommRingCat.of k))}
    {s : ∀ x, (algSpec (CommRingCat.of k)).obj
      (op (pointRing (animatedAlgebras.piZero k) Z.proj x)) ⟶ Z₀}
    (hs : ∀ x y (c : SSet.Edge x y),
      (algSpec _).map (pointMap (animatedAlgebras.piZero k) Z.proj c).op ≫ s x = s y)
    {v w : (dgPoints Z : SSet.{u + 1}) _⦋0⦌} (e : SSet.Edge v w)
    {φ : (algebraOf ((dgPoints.algebra Z).app _ v)).1 ⟶
      (algebraOf ((dgPoints.algebra Z).app _ w)).1}
    (he : (dgPoints.algebra Z).app _ e.edge = (algebraEdge φ).edge) :
    dgPointHom s w =
      Spec.map (CommRingCat.ofHom (CommDGAlgCat.zeroHomologyMap φ).toRingHom) ≫
        dgPointHom s v := by
  have h : (algSpec (CommRingCat.of k)).map
      (pointMap (animatedAlgebras.piZero k) Z.proj (e.map (dgPoints.point Z))).op ≫ s v.1.1 =
        s w.1.1 := hs _ _ _
  rw [dgPointHom, dgPointHom, ← h]
  change Spec.map _ ≫ Spec.map (CommRingCat.ofHom
    (pointMap (animatedAlgebras.piZero k) Z.proj (e.map (dgPoints.point Z))).hom.toRingHom) ≫
      (s v.1.1).left = _
  refine specMap_comp_congr ?_ _
  refine CommRingCat.hom_ext (RingHom.ext fun x => ?_)
  obtain ⟨y, rfl⟩ := (dgPoints.pointRingEquiv v).surjective x
  show (dgPoints.pointRingEquiv w).symm
      ((pointMap (animatedAlgebras.piZero k) Z.proj (e.map (dgPoints.point Z))).hom
        (dgPoints.pointRingEquiv v y)) =
    CommDGAlgCat.zeroHomologyMap φ
      ((dgPoints.pointRingEquiv v).symm (dgPoints.pointRingEquiv v y))
  rw [dgPoints.pointMap_pointRingEquiv e he, AlgEquiv.symm_apply_apply,
    AlgEquiv.symm_apply_apply]

/-- The inverse identifications at a dg point and at its image are compatible. -/
theorem pointRingEquiv_symm_eqToHom (f : X ⟶ Y) (v : (dgPoints X : SSet.{u + 1}) _⦋0⦌)
    (x : pointRing (animatedAlgebras.piZero k) X.proj v.1.1) :
    (dgPoints.pointRingEquiv ((dgPointsMap f).app _ v)).symm
      ((eqToHom (pointRing_map f v.1.1).symm).hom x) = (dgPoints.pointRingEquiv v).symm x := by
  have key : ∀ {A B : CommAlgCat.{u} k} (p : A = B) (z : A),
      (eqToHom p.symm).hom ((eqToHom p).hom z) = z := by
    rintro A _ rfl z
    rfl
  obtain ⟨y, rfl⟩ := (dgPoints.pointRingEquiv v).surjective x
  refine ((dgPoints.pointRingEquiv ((dgPointsMap f).app _ v)).symm_apply_eq).2 ?_
  exact ((congrArg (eqToHom (pointRing_map f v.1.1).symm).hom
    (eqToHom_pointRingEquiv f v y).symm).trans (key _ _)).trans
      (congrArg _ ((dgPoints.pointRingEquiv v).symm_apply_apply y).symm)

/-- Compatibility of point functions with a map, on underlying schemes. -/
theorem left_pointFunction_map (f : X ⟶ Y)
    {X₀ Y₀ : Over (AlgebraicGeometry.Spec (CommRingCat.of k))} {f₀ : X₀ ⟶ Y₀}
    {s : ∀ x, (algSpec (CommRingCat.of k)).obj
      (op (pointRing (animatedAlgebras.piZero k) X.proj x)) ⟶ X₀}
    {t : ∀ y, (algSpec (CommRingCat.of k)).obj
      (op (pointRing (animatedAlgebras.piZero k) Y.proj y)) ⟶ Y₀}
    (hst : ∀ x, t (f.hom.left.app _ x) =
      (algSpec _).map (eqToHom (pointRing_map f x).symm).op ≫ s x ≫ f₀)
    (x : X.points _⦋0⦌) {y : Y.points _⦋0⦌} (hy : y = f.hom.left.app _ x)
    (h : pointRing (animatedAlgebras.piZero k) X.proj x =
      pointRing (animatedAlgebras.piZero k) Y.proj y) :
    (t y).left = Spec.map (CommRingCat.ofHom (eqToHom h).hom.toRingHom) ≫
      (s x).left ≫ f₀.left := by
  subst hy
  rw [hst]
  exact algSpec_map_comp_left (eqToHom h) (s x ≫ f₀)

/-- It commutes with maps of prestacks and of schemes. -/
theorem dgPointHom_map (f : X ⟶ Y) {X₀ Y₀ : Over (AlgebraicGeometry.Spec (CommRingCat.of k))}
    {f₀ : X₀ ⟶ Y₀}
    {s : ∀ x, (algSpec (CommRingCat.of k)).obj
      (op (pointRing (animatedAlgebras.piZero k) X.proj x)) ⟶ X₀}
    {t : ∀ y, (algSpec (CommRingCat.of k)).obj
      (op (pointRing (animatedAlgebras.piZero k) Y.proj y)) ⟶ Y₀}
    (hst : ∀ x, t (f.hom.left.app _ x) =
      (algSpec _).map (eqToHom (pointRing_map f x).symm).op ≫ s x ≫ f₀)
    (v : (dgPoints X : SSet.{u + 1}) _⦋0⦌) :
    dgPointHom t ((dgPointsMap f).app _ v) = dgPointHom s v ≫ f₀.left := by
  rw [dgPointHom, dgPointHom, left_pointFunction_map f hst v.1.1
    (y := ((dgPointsMap f).app _ v).1.1) rfl (pointRing_map f v.1.1).symm]
  exact specMap_comp_eq
    (a := CommRingCat.ofHom
      (dgPoints.pointRingEquiv ((dgPointsMap f).app _ v)).symm.toAlgHom.toRingHom)
    (b := CommRingCat.ofHom (eqToHom (pointRing_map f v.1.1).symm).hom.toRingHom)
    (c := CommRingCat.ofHom (dgPoints.pointRingEquiv v).symm.toAlgHom.toRingHom)
    (ofHom_comp_eq (eqToHom (pointRing_map f v.1.1).symm).hom
      (dgPoints.pointRingEquiv ((dgPointsMap f).app _ v)).symm (dgPoints.pointRingEquiv v).symm
      (pointRingEquiv_symm_eqToHom f v)) _ _

variable (f : X ⟶ Y)

set_option maxHeartbeats 1000000 in
/-- **The scheme under a Čech system**, proper over `H₀` at the base and covered by affine opens
with the rings of the points. -/
theorem exists_cechScheme (hf : IsProperMap f.hom)
    {κ : Type} [Finite κ] {P : κ → Set (X.points _⦋0⦌)}
    (hP : ∀ i, IsZariskiOpen (animatedAlgebras.piZero k) X.proj (P i) ∧ IsAffineSubprestack (P i))
    (hcov : ∀ x, IsField (pointRing (animatedAlgebras.piZero k) X.proj x) → ∃ i, x ∈ P i)
    (D : CoverPoints f P) {Q : Set (Y.points _⦋0⦌)}
    (hQ : IsZariskiOpen (animatedAlgebras.piZero k) Y.proj Q) (hD : D.target = {v | v.1.1 ∈ Q})
    {R : {R : CommDGAlgCat.{u} k // IsSemifree R}}
    (hR : (dgPoints.algebra Y).app _ D.base.1 = algebraVertex R) :
    ∃ (W : Scheme.{u}) (g : W ⟶ AlgebraicGeometry.Spec (CommRingCat.of R.1.zeroHomology))
      (U : κ → W.Opens)
      (χ : ∀ s : {s : Finset κ // s.Nonempty},
        (algebraOf ((dgPoints.algebra X).app _ (D.point s).1)).1.zeroHomology ≃+*
          Γ(W, s.1.inf U)),
      IsProper g ∧ ⨆ i, U i = ⊤ ∧ (∀ i, IsAffineOpen (U i)) ∧
      (∀ (s t : {s : Finset κ // s.Nonempty}) (h : s.1 ⊆ t.1)
        (e : SSet.Edge (D.point s).1 (D.point t).1)
        (φ : (algebraOf ((dgPoints.algebra X).app _ (D.point s).1)).1 ⟶
          (algebraOf ((dgPoints.algebra X).app _ (D.point t).1)).1),
        (dgPoints.algebra X).app _ e.edge = (algebraEdge φ).edge → ∀ a,
          W.presheaf.map (homOfLE (Finset.inf_mono h : t.1.inf U ≤ s.1.inf U)).op (χ s a) =
            χ t (CommDGAlgCat.zeroHomologyMap φ a)) ∧
      ∀ (s : {s : Finset κ // s.Nonempty})
        (c : SSet.Edge D.base.1 ((dgPointsMap f).app _ (D.point s).1))
        (φ : R.1 ⟶ (algebraOf ((dgPoints.algebra X).app _ (D.point s).1)).1),
        (dgPoints.algebra Y).app _ c.edge = (algebraEdge φ).edge → ∀ a,
          Scheme.Modules.baseToSections g (s.1.inf U) a =
            χ s (CommDGAlgCat.zeroHomologyMap φ a) := by
  classical
  have hT := isEquivalence_toAnimated (k := k)
  have : SSet.Quasicategory (dgPoints Y : SSet.{u + 1}) := quasicategory_dgPoints Y
  obtain ⟨X₀, Y₀, e, e', f₀, hX₀, hY₀, hf₀, hprop⟩ := hf
  obtain ⟨s, t, hs, ht, hfull, hfull', hsurj, hsurj', hst⟩ :=
    exists_pointFunctions_of_isUnderlyingMap f hX₀ hY₀ hf₀
  obtain rfl : R = algebraOf ((dgPoints.algebra Y).app _ D.base.1) := by
    rw [hR]
    rfl
  -- the initial points
  have hbase : ∃ hm : D.base.1.1.1 ∈ Q, IsStronglyInitial
      (X := (InfinityCat.fullSubcomplex Y.points Q : SSet.{u + 1}))
        ⟨D.base.1.1.1, (vertex_mem_fullSubcomplex_iff _).2 hm⟩ := by
    have key : ∀ (S : Set ((dgPoints Y : SSet.{u + 1}) _⦋0⦌)) (hS : S = {v | v.1.1 ∈ Q})
        (d : (InfinityCat.fullSubcomplex (dgPoints Y : SSet.{u + 1}) S : SSet.{u + 1}) _⦋0⦌),
        IsStronglyInitial d → ∃ hm : d.1.1.1 ∈ Q, IsStronglyInitial
          (X := (InfinityCat.fullSubcomplex Y.points Q : SSet.{u + 1}))
            ⟨d.1.1.1, (vertex_mem_fullSubcomplex_iff _).2 hm⟩ := by
      rintro _ rfl d hd
      obtain ⟨h, hi⟩ := exists_isStronglyInitial_of_dgPoint hT hQ hd
      exact ⟨(vertex_mem_fullSubcomplex_iff _).1 h, hi⟩
    exact key _ hD D.base D.isInitial_base
  have hpoint : ∀ a : {s : Finset κ // s.Nonempty},
      ∃ hm : (D.point a).1.1.1 ∈ coverOpen f P Q a.1, IsStronglyInitial
        (X := (InfinityCat.fullSubcomplex X.points (coverOpen f P Q a.1) : SSet.{u + 1}))
          ⟨(D.point a).1.1.1, (vertex_mem_fullSubcomplex_iff _).2 hm⟩ := by
    intro a
    have key : ∀ (S : Set ((dgPoints Y : SSet.{u + 1}) _⦋0⦌)) (hS : S = {v | v.1.1 ∈ Q})
        (d : (InfinityCat.fullSubcomplex (dgPoints X : SSet.{u + 1}) (coverSet f P S a.1) :
          SSet.{u + 1}) _⦋0⦌),
        IsStronglyInitial d → ∃ hm : d.1.1.1 ∈ coverOpen f P Q a.1, IsStronglyInitial
          (X := (InfinityCat.fullSubcomplex X.points (coverOpen f P Q a.1) : SSet.{u + 1}))
            ⟨d.1.1.1, (vertex_mem_fullSubcomplex_iff _).2 hm⟩ := by
      rintro _ rfl d hd
      obtain ⟨h, hi⟩ := exists_isStronglyInitial_of_dgPoint hT (O := coverOpen f P Q a.1)
        (isZariskiOpen_coverOpen f (fun i => (hP i).1) hQ a.1) hd
      exact ⟨(vertex_mem_fullSubcomplex_iff _).1 h, hi⟩
    exact key _ hD _ (D.isInitial_point a)
  obtain ⟨hbQ, hbinit⟩ := hbase
  choose hmem hinit using hpoint
  -- the open immersions
  let G := dgPointHom t D.base.1
  let T (a : {s : Finset κ // s.Nonempty}) := dgPointHom s (D.point a).1
  have hiso : ∀ {Z : Prestack k} (v : (dgPoints Z : SSet.{u + 1}) _⦋0⦌),
      IsIso (Spec.map (CommRingCat.ofHom (dgPoints.pointRingEquiv v).symm.toAlgHom.toRingHom)) :=
    fun v => by
      have : IsIso (CommRingCat.ofHom (dgPoints.pointRingEquiv v).symm.toAlgHom.toRingHom) :=
        (dgPoints.pointRingEquiv v).symm.toRingEquiv.toCommRingCatIso.isIso_hom
      infer_instance
  have : IsOpenImmersion G := by
    have := hiso D.base.1
    exact MorphismProperty.comp_mem @IsOpenImmersion
      (Spec.map (CommRingCat.ofHom (dgPoints.pointRingEquiv D.base.1).symm.toAlgHom.toRingHom))
      (t D.base.1.1.1).left inferInstance
      (isOpenImmersion_pointFunction ht hfull' hsurj' hbQ hQ hbinit).1
  have hrangeG : Set.range G = Set.range (t D.base.1.1.1).left := by
    have := hiso D.base.1
    exact range_iso_comp
      (Spec.map (CommRingCat.ofHom (dgPoints.pointRingEquiv D.base.1).symm.toAlgHom.toRingHom))
      (t D.base.1.1.1).left
  have hTopen : ∀ a, IsOpenImmersion (T a) := fun a => by
    have := hiso (D.point a).1
    exact MorphismProperty.comp_mem @IsOpenImmersion
      (Spec.map (CommRingCat.ofHom
        (dgPoints.pointRingEquiv (D.point a).1).symm.toAlgHom.toRingHom))
      (s (D.point a).1.1.1).left inferInstance
      (isOpenImmersion_pointFunction hs hfull hsurj (hmem a)
        (isZariskiOpen_coverOpen f (fun i => (hP i).1) hQ a.1) (hinit a)).1
  have hrangeT : ∀ a, Set.range (T a) = Set.range (s (D.point a).1.1.1).left := fun a => by
    have := hiso (D.point a).1
    exact range_iso_comp
      (Spec.map (CommRingCat.ofHom (dgPoints.pointRingEquiv (D.point a).1).symm.toAlgHom.toRingHom))
      (s (D.point a).1.1.1).left
  -- the points over the base
  have hTG : ∀ (a : {s : Finset κ // s.Nonempty})
      (c : SSet.Edge D.base.1 ((dgPointsMap f).app _ (D.point a).1))
      (φ : (algebraOf ((dgPoints.algebra Y).app _ D.base.1)).1 ⟶
        (algebraOf ((dgPoints.algebra X).app _ (D.point a).1)).1),
      (dgPoints.algebra Y).app _ c.edge = (algebraEdge φ).edge →
      T a ≫ f₀.left =
        Spec.map (CommRingCat.ofHom (CommDGAlgCat.zeroHomologyMap φ).toRingHom) ≫ G :=
    fun a c φ hc => (dgPointHom_map f hst _).symm.trans
      (dgPointHom_edge ht (w := (dgPointsMap f).app _ (D.point a).1) c (φ := φ) hc)
  -- the scheme
  let W : Scheme.{u} := Limits.pullback f₀.left G
  let g : W ⟶ AlgebraicGeometry.Spec _ := Limits.pullback.snd f₀.left G
  let j : W ⟶ X₀.left := Limits.pullback.fst f₀.left G
  have hw : j ≫ f₀.left = g ≫ G := Limits.pullback.condition
  have hlift : ∀ a, ∃ L : _ ⟶ W, L ≫ j = T a := fun a => by
    obtain ⟨c⟩ := D.isInitial_base.nonempty_edge
      ⟨(dgPointsMap f).app _ (D.point a).1, (vertex_mem_fullSubcomplex_iff _).2
        ((vertex_mem_fullSubcomplex_iff _).1 (D.point a).2).2⟩
    obtain ⟨φ, hφ⟩ := exists_algebraEdge_eq
      (((c.map (InfinityCat.fullSubcomplex _ _).ι).map (dgPoints.algebra Y)).ofEq
        (algebraVertex_algebraOf _).symm (algebraVertex_algebraOf _).symm)
    exact ⟨Limits.pullback.lift (T a) _ (hTG a (c.map (InfinityCat.fullSubcomplex _ _).ι) φ hφ.symm),
      Limits.pullback.lift_fst _ _ _⟩
  choose L hL using hlift
  have hLopen : ∀ a, IsOpenImmersion (L a) := fun a => by
    have : IsOpenImmersion (L a ≫ j) := by rw [hL a]; exact hTopen a
    exact IsOpenImmersion.of_comp (L a) j
  have hrangeL : ∀ a (w : W), w ∈ Set.range (L a) ↔ j w ∈ Set.range (s (D.point a).1.1.1).left := by
    intro a w
    rw [← hrangeT, ← hL a]
    refine ⟨?_, ?_⟩
    · rintro ⟨x, rfl⟩
      exact ⟨x, rfl⟩
    · rintro ⟨x, hx⟩
      exact ⟨x, (Scheme.Hom.isOpenEmbedding j).injective hx⟩
  -- membership read on points over fields
  have hfields : ∀ z : X₀.left, ∃ v,
      IsField (pointRing (animatedAlgebras.piZero k) X.proj (X.classicalPointVertex v)) ∧
      Set.range (s (X.classicalPointVertex v)).left = {z} := exists_fieldPoint_range_eq hsurj
  have hTv : ∀ (a : {s : Finset κ // s.Nonempty}) (z : X₀.left) v,
      Set.range (s (X.classicalPointVertex v)).left = {z} →
      (z ∈ Set.range (s (D.point a).1.1.1).left ↔
        X.classicalPointVertex v ∈ coverOpen f P Q a.1) := fun a z v hv => by
    rw [classicalPointVertex_mem_iff_range_subset hsurj hs hfull
      (isZariskiOpen_coverOpen f (fun i => (hP i).1) hQ a.1) (hmem a) (hinit a) v, hv,
      Set.singleton_subset_iff]
  let one (i : κ) : {s : Finset κ // s.Nonempty} := ⟨{i}, Finset.singleton_nonempty i⟩
  let U (i : κ) : W.Opens := (L (one i)).opensRange
  have hU : ∀ a : {s : Finset κ // s.Nonempty}, a.1.inf U = (L a).opensRange := fun a => by
    refine TopologicalSpace.Opens.ext (Set.ext fun w => ?_)
    obtain ⟨v, -, hv⟩ := hfields (j w)
    have hinf : ∀ l : Finset κ, w ∈ l.inf U ↔ ∀ i ∈ l, w ∈ U i := fun l => by
      induction l using Finset.induction_on with
      | empty => simp
      | insert i l _ ih => simp [Finset.inf_insert, ih]
    refine (hinf a.1).trans (Iff.trans ?_ ((hrangeL a w).trans (hTv a _ v hv)).symm)
    have hi : ∀ i, w ∈ U i ↔ X.classicalPointVertex v ∈ coverOpen f P Q {i} := fun i =>
      (hrangeL (one i) w).trans (hTv (one i) _ v hv)
    refine ⟨fun h => ?_, fun h i hia => (hi i).2 ⟨fun l hl => ?_, h.2⟩⟩
    · obtain ⟨i, hia⟩ := a.2
      exact ⟨fun l hl => ((hi l).1 (h l hl)).1 l (Finset.mem_singleton_self l),
        ((hi i).1 (h i hia)).2⟩
    · rw [Finset.mem_singleton.1 hl]
      exact h.1 i hia
  have hcover : ⨆ i, U i = ⊤ := top_unique fun w _ => by
    rw [TopologicalSpace.Opens.mem_iSup]
    obtain ⟨v, hv', hv⟩ := hfields (j w)
    have hvQ : f.hom.left.app _ (X.classicalPointVertex v) ∈ Q := by
      rw [← classicalPointVertex_map f v]
      refine (classicalPointVertex_mem_iff_range_subset hsurj' ht hfull' hQ hbQ hbinit _).2 ?_
      rw [classicalPointVertex_map f v, hst, ← hrangeG]
      rintro _ ⟨x, rfl⟩
      obtain ⟨y, hy⟩ : ∃ y, (s (X.classicalPointVertex v)).left y = j w :=
        hv.symm.subset rfl
      refine ⟨g w, ?_⟩
      have hx : (s (X.classicalPointVertex v)).left
          (((algSpec _).map (eqToHom (pointRing_map f (X.classicalPointVertex v)).symm).op).left x) =
            j w := hv.subset ⟨_, rfl⟩
      exact (congrArg (fun m : W ⟶ Y₀.left => m w) hw).symm.trans (congrArg f₀.left hx.symm)
    obtain ⟨i, hi⟩ := hcov _ hv'
    refine ⟨i, (hrangeL (one i) w).2 ((hTv (one i) _ v hv).2 ⟨fun l hl => ?_, hvQ⟩)⟩
    rw [Finset.mem_singleton.1 hl]
    exact hi
  choose χ hχ using fun a => exists_ringEquiv_of_opensRange (L a) (hU a)
  refine ⟨W, g, U, χ, IsProper.isStableUnderBaseChange.of_isPullback (IsPullback.of_hasPullback f₀.left G) hprop, hcover,
    fun i => isAffineOpen_opensRange (L (one i)), fun a b h c φ hc x => ?_, fun a c φ hc x => ?_⟩
  · rw [hχ, hχ]
    refine chartSections_res (L a) (L b)
      (θ := CommRingCat.ofHom (CommDGAlgCat.zeroHomologyMap φ).toRingHom) ?_ (hU a) (hU b) _ x
    rw [← cancel_mono j, Category.assoc, hL, hL]
    exact dgPointHom_edge hs c hc
  · rw [hχ]
    refine baseToSections_eq_chartSections g (L a)
      (θ := CommRingCat.ofHom (CommDGAlgCat.zeroHomologyMap φ).toRingHom) ?_ (hU a) x
    rw [← cancel_mono G, Category.assoc, ← hw, ← Category.assoc, hL]
    exact hTG a c φ hc

end DerivedGeometry.Prestack

end
