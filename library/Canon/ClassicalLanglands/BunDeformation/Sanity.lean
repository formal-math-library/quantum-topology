import Canon.ClassicalLanglands.BunDeformation
import Canon.Lemmas.ClassicalLanglands.AssociatedBundle.Constant
import Canon.Lemmas.ClassicalLanglands.BunG.Automorphism.InfinitesimalAut
import Canon.Lemmas.ClassicalLanglands.BunG.Descent.Fibred
import Canon.Lemmas.ClassicalLanglands.Torsor.SquareRootTwo
import Canon.Lemmas.FurtherTheory.BunAutomorphism.Lie
import Canon.Lemmas.StatementNotions.SpecialLinearTangent
import Canon.Lemmas.StatementNotions.TrivialTorsorSection
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra

/-!
# Tests for infinitesimal automorphisms of bundles

The point of a torsor is the torsor again, with the same isomorphisms, and every point over the
field arises so; that of the square roots of two has no section. It has trivial deformations. The
zero section of the adjoint bundle moves nothing, and a constant section `ξ` moves a point by `1 + ε ξ`. For an
arbitrary group, on a quasi-compact quasi-separated scheme, a translation commutes with the action,
fixes the closed fibre, turns sums of sections into composites and determines its section. For the
multiplicative group the section of `d/dt` does move the trivial bundle, and for `SL₂` some
translation moves a point over the unit to `!![1, ε; 0, 1]`.
-/

noncomputable section

namespace ClassicalLanglands.BunDeformationSanity

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
open scoped MonObj TensorProduct

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}

section Point

variable {G : Over (Spec (CommRingCat.of k))} [GrpObj G]

/-- The point given by a torsor is that torsor again. -/
theorem isIso_pullbackFst_ofTorsor (E : SchemeTorsor G X) :
    IsIso (E.pullbackFst (fst X (Bun.ofTorsor E).base)) := by
  show IsIso (E.pullbackFst (fst X (pointBase k)))
  have : IsIso (fst X (pointBase k)) :=
    ⟨lift (𝟙 X) (Over.homMk X.hom (Category.comp_id _)),
      CartesianMonoidalCategory.hom_ext _ _ (by simp)
        (Over.mkIdTerminal.hom_ext _ _),
      lift_fst _ _⟩
  exact IsPullback.isIso_fst_of_isIso (E.isPullback_pullbackFst _) this

/-- The point given by a torsor lies over `Spec k`: each test scheme has one map to its base. -/
theorem subsingleton_hom_base_ofTorsor (E : SchemeTorsor G X)
    (S : Over (Spec (CommRingCat.of k))) : Subsingleton (S ⟶ (Bun.ofTorsor E).base) :=
  ⟨fun f g => Over.mkIdTerminal.hom_ext f g⟩

/-- The family of a torsor maps to it equivariantly over `X × Spec k → X`, isomorphically. -/
theorem exists_mapOver_ofTorsor (E : SchemeTorsor G X) :
    ∃ φ : SchemeTorsor.MapOver (fst X (Bun.ofTorsor E).base) (Bun.ofTorsor E).torsor E,
      IsIso φ.hom :=
  ⟨.ofPullback E _, isIso_pullbackFst_ofTorsor E⟩

/-- A map of families over an isomorphism of test schemes is an isomorphism. -/
theorem nonempty_iso_of_hom {P Q : Bun X G} (f : P ⟶ Q) [IsIso f.base] : Nonempty (P ≅ Q) := by
  let e := SchemeTorsor.MapOver.idMap Q.torsor (f := 𝟙 (X ⊗ Q.base)) rfl
  have w : (X ◁ inv f.base) ≫ (X ◁ f.base) = 𝟙 (X ⊗ Q.base) := by
    rw [← MonoidalCategory.whiskerLeft_comp, IsIso.inv_hom_id, MonoidalCategory.whiskerLeft_id]
  let g : Q ⟶ P := { base := inv f.base, map := f.map.lift e _ w }
  have hg : g ≫ f = 𝟙 Q :=
    Bun.Hom.ext' (IsIso.inv_hom_id f.base) (SchemeTorsor.MapOver.lift_hom_fst f.map e _ w)
  exact ⟨⟨f, g, Bun.hom_ext_of_map f (IsIso.hom_inv_id f.base) (by
    rw [← Bun.comp_hom, Category.assoc, hg, Category.comp_id, Bun.id_hom, Category.id_comp]),
    hg⟩⟩

/-- The section `X → X × Spec k` of the projection. -/
def toPointFamily (X : Over (Spec (CommRingCat.of k))) : X ⟶ X ⊗ pointBase k :=
  lift (𝟙 X) (Over.homMk X.hom (Category.comp_id _))

/-- Isomorphic families come from isomorphic torsors, and conversely. -/
theorem nonempty_iso_ofTorsor_iff (E E' : SchemeTorsor G X) :
    Nonempty (Bun.ofTorsor E ≅ Bun.ofTorsor E') ↔ Nonempty (E ≅ E') := by
  let p (F : SchemeTorsor G X) : SchemeTorsor.MapOver (fst X (pointBase k))
      (Bun.ofTorsor F).torsor F := .ofPullback F _
  refine ⟨fun ⟨f⟩ => ?_, fun ⟨e⟩ => ?_⟩
  · let i : SchemeTorsor.MapOver (toPointFamily X) E (Bun.ofTorsor E).torsor :=
      (p E).lift (SchemeTorsor.MapOver.idMap E (f := 𝟙 X) rfl) _ (lift_fst _ _)
    refine ⟨((i.comp f.hom.map).comp (p E')).toIso ?_⟩
    show ((toPointFamily X) ≫ X ◁ f.hom.base) ≫ fst X (pointBase k) = 𝟙 X
    exact ((Category.assoc _ _ _).trans
      (congrArg (toPointFamily X ≫ ·) (whiskerLeft_fst _ _))).trans (lift_fst _ _)
  · let f : Bun.ofTorsor E ⟶ Bun.ofTorsor E' :=
      { base := 𝟙 (pointBase k)
        map := (p E').lift ((p E).comp (.ofIso e)) (X ◁ 𝟙 (pointBase k))
          ((whiskerLeft_fst _ _).trans (Category.comp_id _).symm) }
    have : IsIso f.base := inferInstanceAs (IsIso (𝟙 (pointBase k)))
    exact nonempty_iso_of_hom f

/-- Every family over `Spec k` is that of a torsor on `X`. -/
theorem exists_iso_ofTorsor (P : Bun X G) (h : P.base = pointBase k) :
    ∃ E : SchemeTorsor G X, Nonempty (Bun.ofTorsor E ≅ P) := by
  obtain ⟨S, T⟩ := P
  subst h
  have w : fst X (pointBase k) ≫ toPointFamily X = X ◁ 𝟙 (pointBase k) :=
    CartesianMonoidalCategory.hom_ext _ _ (by simp [toPointFamily])
      (Over.mkIdTerminal.hom_ext _ _)
  let f : Bun.ofTorsor (T.pullback (toPointFamily X)) ⟶ ⟨pointBase k, T⟩ :=
    { base := 𝟙 (pointBase k)
      map := (SchemeTorsor.MapOver.ofPullback (T.pullback (toPointFamily X))
          (fst X (pointBase k))).compOver (.ofPullback T _) w }
  have : IsIso f.base := inferInstanceAs (IsIso (𝟙 (pointBase k)))
  exact ⟨_, nonempty_iso_of_hom f⟩

variable (M : Type u) [AddCommGroup M] [Module k M] [Module kᵐᵒᵖ M] [IsCentralScalar k M]

/-- Every point has a trivial deformation. -/
theorem nonempty_trivialDeformation (P : Bun X G) (h : P.base = pointBase k) :
    Nonempty (TrivialDeformation (M := M) Bun.toBase P) := by
  obtain ⟨S, T⟩ := P
  subst h
  have w : squareZeroPoint k M ≫ squareZeroToPoint k M = 𝟙 (pointBase k) :=
    Over.OverMorphism.ext ((Over.w (squareZeroPoint k M)).trans rfl)
  let a : Bun X G := ⟨squareZeroBase k M, T.pullback (X ◁ squareZeroToPoint k M)⟩
  let r : a ⟶ ⟨pointBase k, T⟩ :=
    { base := squareZeroToPoint k M, map := .ofPullback T _ }
  let i : (⟨pointBase k, T⟩ : Bun X G) ⟶ a :=
    { base := squareZeroPoint k M
      map := r.map.lift (SchemeTorsor.MapOver.idMap T (f := 𝟙 _) rfl) (X ◁ squareZeroPoint k M)
        (by rw [← MonoidalCategory.whiskerLeft_comp, w, MonoidalCategory.whiskerLeft_id]) }
  exact ⟨{
    obj := a
    incl := i
    isStronglyCartesian :=
      have : Bun.toBase.IsHomLift (squareZeroPoint k M) i := IsHomLift.map Bun.toBase i
      inferInstance
    retraction := r
    retraction_isStronglyCartesian :=
      have : Bun.toBase.IsHomLift (squareZeroToPoint k M) r := IsHomLift.map Bun.toBase r
      inferInstance
    incl_retraction := Bun.Hom.ext' w (r.map.isPullback.lift_fst _ _ _) }⟩

/-- A point of the deformed bundle over the dual numbers sees the function `ε` as `ε`. -/
theorem overMap_dualNumberFunction {P : Bun X G} (d : Deformation (M := k) Bun.toBase P)
    (σ : squareZeroBase k k ⟶ d.obj.torsor.tot) (hσ : σ ≫ Bun.toDualNumbers d = 𝟙 _) :
    overMap σ.left (Over.w σ) (W := ⊤) (W' := ⊤) le_top (Bun.dualNumberFunction d) =
      toSpecSections (TrivSqZeroExt k k) (TrivSqZeroExt.inr 1) :=
  let x := toSpecSections (k := k) (TrivSqZeroExt k k) (TrivSqZeroExt.inr 1 : TrivSqZeroExt k k)
  (overMap_comp (Bun.toDualNumbers d).left (Over.w _) σ.left (Over.w σ)
    (W := ⊤) (W' := ⊤) (W'' := ⊤) le_top le_top x).trans
      ((overMap_congr (congrArg CommaMorphism.left hσ).symm
        (Category.id_comp _) _ le_rfl _ x).symm.trans (overMap_id x))

/-- A point of the deformed bundle over the dual numbers sees a nonzero `ε`. -/
theorem dualNumberFunction_ne_zero {P : Bun X G} (d : Deformation (M := k) Bun.toBase P)
    (σ : squareZeroBase k k ⟶ d.obj.torsor.tot) (hσ : σ ≫ Bun.toDualNumbers d = 𝟙 _) :
    Bun.dualNumberFunction d ≠ 0 := by
  intro h0
  have h := (overMap_dualNumberFunction d σ hσ).symm.trans
    ((congrArg (overMap σ.left (Over.w σ) (W := ⊤) (W' := ⊤) le_top) h0).trans (map_zero _))
  have := congrArg (Scheme.ΓSpecIso (CommRingCat.of (TrivSqZeroExt k k))).hom.hom h
  have h1 : (TrivSqZeroExt.inr 1 : TrivSqZeroExt k k) = 0 :=
    (congrArg (fun f => f.hom (TrivSqZeroExt.inr 1))
      (Scheme.ΓSpecIso (CommRingCat.of (TrivSqZeroExt k k))).inv_hom_id).symm.trans
      (this.trans (map_zero _))
  exact one_ne_zero (congrArg TrivSqZeroExt.snd h1)

/-- A point of a torsor over a point `x` of the base gives a point of each trivial deformation
over the dual numbers, and that point retracts to it. -/
theorem exists_section {E : SchemeTorsor G X} (t : TrivialDeformation (M := k) Bun.toBase
    (Bun.ofTorsor E)) (e : pointBase k ⟶ E.tot) :
    ∃ σ : squareZeroBase k k ⟶ t.obj.torsor.tot,
      σ ≫ Bun.toDualNumbers t.toDeformation = 𝟙 _ ∧
      σ ≫ t.retraction.map.hom ≫ E.pullbackFst (fst X (Bun.ofTorsor E).base) =
        squareZeroToPoint k k ≫ e := by
  have := t.isHomLift
  have h : t.obj.base = squareZeroBase k k :=
    IsHomLift.codomain_eq Bun.toBase (squareZeroPoint k k) t.incl
  let q : pointBase k ⟶ (Bun.ofTorsor E).torsor.tot :=
    (E.isPullback_pullbackFst (fst X (pointBase k))).lift e (lift (e ≫ E.proj) (𝟙 _)) (by simp)
  have hq : q ≫ (Bun.ofTorsor E).torsor.proj = lift (e ≫ E.proj) (𝟙 _) :=
    (E.isPullback_pullbackFst (fst X (pointBase k))).lift_snd _ _ _
  refine ⟨t.retraction.map.isPullback.lift (squareZeroToPoint k k ≫ q)
    (lift (squareZeroToPoint k k ≫ e ≫ E.proj) (eqToHom h.symm)) ?_, ?_, ?_⟩
  · exact (Category.assoc _ _ _).trans ((congrArg (squareZeroToPoint k k ≫ ·) hq).trans
      ((comp_lift _ _ _).trans ((congrArg (lift _) (Over.mkIdTerminal.hom_ext _ _)).trans
        (lift_whiskerLeft _ _ _).symm)))
  · show _ ≫ t.obj.torsor.proj ≫ snd X t.obj.base ≫ eqToHom h = _
    rw [← Category.assoc, IsPullback.lift_snd, lift_snd_assoc, eqToHom_trans]
    rfl
  · exact ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (IsPullback.lift_fst _ _ _ _))).trans
      ((Category.assoc _ _ _).trans
        (congrArg _ ((E.isPullback_pullbackFst (fst X (pointBase k))).lift_fst _ _ _)))

end Point

/-- The family of the torsor of square roots of two has no rational point, so it is no family of
a trivial torsor; it does have a real one. -/
theorem isEmpty_section_ofTorsor_rootsOfTwo :
    IsEmpty (𝟙_ (Over (Spec (CommRingCat.of ℚ))) ⟶
        (Bun.ofTorsor SchemeTorsor.rootsOfTwo).torsor.tot) ∧
      Nonempty (SplitTorus.spec ℚ ℝ ⟶ (Bun.ofTorsor SchemeTorsor.rootsOfTwo).torsor.tot) := by
  obtain ⟨φ, hφ⟩ := exists_mapOver_ofTorsor SchemeTorsor.rootsOfTwo
  obtain ⟨r⟩ := SchemeTorsor.exists_real_point
  exact ⟨⟨fun s => SchemeTorsor.isEmpty_rootsOfTwo.false (s ≫ φ.hom)⟩, ⟨r ≫ (@asIso _ _ _ _ φ.hom hφ).inv⟩⟩

variable {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {E : SchemeTorsor ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))) X}

/-- The zero section gives the point `1` of the group. -/
theorem infinitesimalTranslation_zero {T : Over (Spec (CommRingCat.of k))} (g : T ⟶ E.tot)
    (ε : overSections T.hom (⊤ : T.left.Opens)) (hε : ε * ε = 0) :
    SchemeTorsor.infinitesimalTranslation g ε hε (0 : Γ(E.adjointBundle, ⊤)) = 1 := by
  have e : (SchemeTorsor.infinitesimalPointHom g ε hε (0 : Γ(E.adjointBundle, ⊤))).toRingHom =
      (algebraMap k _).comp (Bialgebra.counitAlgHom k H).toRingHom := by
    refine RingHom.ext fun f => ?_
    have hs : SchemeTorsor.sectionFunction E (0 : Γ(E.adjointBundle, ⊤)) = 0 := rfl
    simp [SchemeTorsor.infinitesimalPointHom, hs]
  have e' : CommRingCat.ofHom (algebraMap k (overSections T.hom (⊤ : T.left.Opens))) =
      (Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ T.hom.appTop := by
    rw [Scheme.Hom.appTop, Scheme.Hom.app_eq_appLE]
    rfl
  refine Over.OverMorphism.ext ?_
  rw [Hom.one_def, SchemeTorsor.infinitesimalTranslation, one_spec_asOver_spec]
  simp only [Over.homMk_left, Over.comp_left, e]
  have hc : CommRingCat.ofHom ((algebraMap k (overSections T.hom (⊤ : T.left.Opens))).comp
      (Bialgebra.counitAlgHom k H).toRingHom) =
        CommRingCat.ofHom (Bialgebra.counitAlgHom k H).toRingHom ≫
          CommRingCat.ofHom (algebraMap k (overSections T.hom (⊤ : T.left.Opens))) := rfl
  have key : T.left.toSpecΓ ≫
      Spec.map ((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ T.hom.appTop) = T.hom := by
    rw [Spec.map_comp, ← Scheme.toSpecΓ_naturality_assoc, toSpecΓ_SpecMap_ΓSpecIso_inv]
    exact Category.comp_id _
  refine (congrArg (fun φ => T.left.toSpecΓ ≫ Spec.map φ) (hc.trans (congrArg _ e'))).trans
    ((congrArg (T.left.toSpecΓ ≫ ·) (Spec.map_comp _ _)).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) key).trans ?_)))
  exact congrArg (T.hom ≫ ·) (Category.id_comp _).symm

/-- The pullback of functions along a translation. -/
theorem translation_appTop {T : Over (Spec (CommRingCat.of k))} (g : T ⟶ E.tot)
    (ε : overSections T.hom (⊤ : T.left.Opens)) (hε : ε * ε = 0)
    (s : Γ(E.adjointBundle, ⊤))
    (f : H) :
    (SchemeTorsor.infinitesimalTranslation g ε hε s).left.appTop.hom
        ((Scheme.ΓSpecIso (CommRingCat.of H)).inv.hom f) =
      SchemeTorsor.infinitesimalPointHom g ε hε s f := by
  have h : (Scheme.ΓSpecIso (CommRingCat.of H)).inv ≫ (T.left.toSpecΓ ≫ Spec.map
      (CommRingCat.ofHom (SchemeTorsor.infinitesimalPointHom g ε hε s).toRingHom)).appTop =
        CommRingCat.ofHom (SchemeTorsor.infinitesimalPointHom g ε hε s).toRingHom := by
    simp
    rfl
  exact congrArg (fun φ => φ.hom f) h

/-- The zero section of the adjoint bundle moves nothing. -/
theorem translateBySection_zero (t : TrivialDeformation (M := k) Bun.toBase (Bun.ofTorsor E)) :
    Bun.translateBySection t 0 = 𝟙 _ := by
  rw [Bun.translateBySection, infinitesimalTranslation_zero]
  exact t.obj.torsor.action.act_one_point _

/-- A translation moves nothing exactly when its point of the group is `1`. -/
theorem translateBySection_eq_id_iff
    (t : TrivialDeformation (M := k) Bun.toBase (Bun.ofTorsor E)) (s : Γ(E.adjointBundle, ⊤)) :
    Bun.translateBySection t s = 𝟙 _ ↔
      SchemeTorsor.infinitesimalTranslation
        (t.retraction.map.hom ≫ E.pullbackFst (fst X (Bun.ofTorsor E).base))
        (Bun.dualNumberFunction t.toDeformation)
        (Bun.dualNumberFunction_mul_self t.toDeformation) s = 1 := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have h1 := t.obj.torsor.action.act_one_point (𝟙 t.obj.torsor.tot)
    have e := t.obj.torsor.isPullback.hom_ext
      (h.trans h1.symm) ((lift_fst _ _).trans (lift_fst _ _).symm)
    simpa using congrArg (· ≫ snd _ _) e
  · rw [Bun.translateBySection, h]
    exact t.obj.torsor.action.act_one_point _

section QuasiCompact

variable [CompactSpace X.left] [QuasiSeparatedSpace X.left]

/-- A translation commutes with the action of the group, commutative or not: moving `p g` by the
section is moving `p` and then applying `g`. -/
theorem act_translateBySection (t : TrivialDeformation (M := k) Bun.toBase (Bun.ofTorsor E))
    (s : Γ(E.adjointBundle, ⊤)) :
    t.obj.torsor.act ≫ Bun.translateBySection t s =
      lift (fst _ _ ≫ Bun.translateBySection t s) (snd _ _) ≫ t.obj.torsor.act := by
  obtain ⟨e, he, -⟩ := Bun.exists_equiv_infinitesimalAut t
  rw [← he s]
  exact (e s).1.hom.map.act_hom

/-- A translation is the identity on the closed fibre of the deformation. -/
theorem incl_translateBySection (t : TrivialDeformation (M := k) Bun.toBase (Bun.ofTorsor E))
    (s : Γ(E.adjointBundle, ⊤)) :
    t.incl.map.hom ≫ Bun.translateBySection t s = t.incl.map.hom := by
  obtain ⟨e, he, -⟩ := Bun.exists_equiv_infinitesimalAut t
  rw [← he s]
  exact congrArg (fun f : Bun.ofTorsor E ⟶ t.obj => f.map.hom) (e s).2.2

/-- The translation by a sum is the composite of the two translations, in either order. -/
theorem translateBySection_add (t : TrivialDeformation (M := k) Bun.toBase (Bun.ofTorsor E))
    (s s' : Γ(E.adjointBundle, ⊤)) :
    Bun.translateBySection t (s + s') =
      Bun.translateBySection t s' ≫ Bun.translateBySection t s := by
  obtain ⟨e, he, hadd⟩ := Bun.exists_equiv_infinitesimalAut t
  rw [← he s, ← he s', ← he (s + s'), hadd]
  rfl

/-- A section is determined by its translation. -/
theorem translateBySection_injective (t : TrivialDeformation (M := k) Bun.toBase (Bun.ofTorsor E)) :
    Function.Injective (Bun.translateBySection t) := by
  obtain ⟨e, he, -⟩ := Bun.exists_equiv_infinitesimalAut t
  intro s s' h
  rw [← he s, ← he s'] at h
  refine e.injective (Subtype.ext (Iso.ext (Bun.Hom.ext' ?_ h)))
  have h₁ := (e s).2.1
  have h₂ := (e s').2.1
  exact (IsHomLift.fac' Bun.toBase (𝟙 (squareZeroBase k k)) (e s).1.hom).trans
    (IsHomLift.fac' Bun.toBase (𝟙 (squareZeroBase k k)) (e s').1.hom).symm

end QuasiCompact

/-- A translation moves points along the fibres. -/
theorem translateBySection_proj (t : TrivialDeformation (M := k) Bun.toBase (Bun.ofTorsor E))
    (s : Γ(E.adjointBundle, ⊤)) :
    Bun.translateBySection t s ≫ t.obj.torsor.proj = t.obj.torsor.proj := by
  rw [Bun.translateBySection, Category.assoc, t.obj.torsor.act_proj, lift_fst_assoc,
    Category.id_comp]

/-- A section with the constant value `ξ` moves a point of the deformed bundle over the dual
numbers by the point of the group at which a function `f` takes the value `f(1) + ξ(f) ε`. -/
theorem translateBySection_constant
    (t : TrivialDeformation (M := k) Bun.toBase (Bun.ofTorsor E)) (s : Γ(E.adjointBundle, ⊤))
    (ξ : HopfAlgebra.PointDerivation k H)
    (hs : SchemeTorsor.sectionFunction E s = 1 ⊗ₜ[k] ξ)
    (σ : squareZeroBase k k ⟶ t.obj.torsor.tot)
    (hσ : σ ≫ Bun.toDualNumbers t.toDeformation = 𝟙 _) :
    ∃ γ : squareZeroBase k k ⟶ (Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k)),
      σ ≫ Bun.translateBySection t s = lift σ γ ≫ t.obj.torsor.act ∧
      ∀ f : H, γ.left.appTop.hom ((Scheme.ΓSpecIso (CommRingCat.of H)).inv.hom f) =
        toSpecSections (k := k) (TrivSqZeroExt k k) (TrivSqZeroExt.inl (Coalgebra.counit f) +
          TrivSqZeroExt.inr (HopfAlgebra.PointDerivation.toForm k H ξ f)) := by
  refine ⟨σ ≫ SchemeTorsor.infinitesimalTranslation
      (t.retraction.map.hom ≫ E.pullbackFst (fst X (Bun.ofTorsor E).base))
      (Bun.dualNumberFunction t.toDeformation)
      (Bun.dualNumberFunction_mul_self t.toDeformation) s,
    by rw [Bun.translateBySection, ← Category.assoc, comp_lift, Category.comp_id], fun f => ?_⟩
  have hp : SchemeTorsor.infinitesimalPointHom
      (t.retraction.map.hom ≫ E.pullbackFst (fst X (Bun.ofTorsor E).base))
      (Bun.dualNumberFunction t.toDeformation)
      (Bun.dualNumberFunction_mul_self t.toDeformation) s f =
        Coalgebra.counit (R := k) f • 1 +
          HopfAlgebra.PointDerivation.toForm k H ξ f • Bun.dualNumberFunction t.toDeformation := by
    simp [SchemeTorsor.infinitesimalPointHom, hs, Algebra.smul_def, mul_comm]
  have hc : ∀ y : overSections t.obj.torsor.tot.hom (⊤ : t.obj.torsor.tot.left.Opens),
      σ.left.appTop.hom y = overMap σ.left (Over.w σ) (W := ⊤) (W' := ⊤) le_top y := fun y => by
    rw [Scheme.Hom.appTop, Scheme.Hom.app_eq_appLE]
    rfl
  refine Eq.trans ?_ (?_ : overMap σ.left (Over.w σ) (W := ⊤) (W' := ⊤) le_top
    (Coalgebra.counit (R := k) f • 1 + HopfAlgebra.PointDerivation.toForm k H ξ f •
      Bun.dualNumberFunction t.toDeformation) = _)
  · rw [← hc, ← hp, ← translation_appTop]
    rfl
  · rw [map_add, map_smul, map_smul, map_one, overMap_dualNumberFunction _ σ hσ, ← map_smul,
      ← map_one (toSpecSections (k := k) (TrivSqZeroExt k k)), ← map_smul, ← map_add]
    congr 1
    ext <;> simp

/-- Where a section takes the value `ξ`, it moves a point of the deformed bundle by the point
`1 + ε ξ` of the group. -/
theorem translateBySection_value
    (t : TrivialDeformation (M := k) Bun.toBase (Bun.ofTorsor E)) (s : Γ(E.adjointBundle, ⊤))
    (ξ : HopfAlgebra.PointDerivation k H) (σ : squareZeroBase k k ⟶ t.obj.torsor.tot)
    (hσ : σ ≫ Bun.toDualNumbers t.toDeformation = 𝟙 _)
    (hs : ∀ f : H, globalMap (σ ≫ t.retraction.map.hom ≫
        E.pullbackFst (fst X (Bun.ofTorsor E).base))
      (totalFunctions E (sectionForm (E.sectionFunction s) f)) =
        algebraMap k _ (HopfAlgebra.PointDerivation.toForm k H ξ f)) :
    ∃ γ : squareZeroBase k k ⟶ (Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k)),
      σ ≫ Bun.translateBySection t s = lift σ γ ≫ t.obj.torsor.act ∧
      ∀ f : H, γ.left.appTop.hom ((Scheme.ΓSpecIso (CommRingCat.of H)).inv.hom f) =
        toSpecSections (k := k) (TrivSqZeroExt k k) (TrivSqZeroExt.inl (Coalgebra.counit f) +
          TrivSqZeroExt.inr (HopfAlgebra.PointDerivation.toForm k H ξ f)) := by
  let g := t.retraction.map.hom ≫ E.pullbackFst (fst X (Bun.ofTorsor E).base)
  refine ⟨σ ≫ SchemeTorsor.infinitesimalTranslation g (Bun.dualNumberFunction t.toDeformation)
      (Bun.dualNumberFunction_mul_self t.toDeformation) s,
    by rw [Bun.translateBySection, ← Category.assoc, comp_lift, Category.comp_id], fun f => ?_⟩
  have hp : SchemeTorsor.infinitesimalPointHom g (Bun.dualNumberFunction t.toDeformation)
      (Bun.dualNumberFunction_mul_self t.toDeformation) s f =
        algebraMap k _ (Coalgebra.counit f) + Bun.dualNumberFunction t.toDeformation *
          SchemeTorsor.functionsMap g (sectionForm (E.sectionFunction s) f) :=
    congrArg (fun F => F.ofConv f) (FurtherTheory.toLinearMap_infinitesimalPointHom g _
      (Bun.dualNumberFunction_mul_self t.toDeformation) s)
  have hc : ∀ y : globalFunctions t.obj.torsor.tot, σ.left.appTop.hom y = globalMap σ y :=
    fun y => by
      rw [Scheme.Hom.appTop, Scheme.Hom.app_eq_appLE]
      rfl
  have he : globalMap σ (Bun.dualNumberFunction t.toDeformation) =
      toSpecSections (k := k) (TrivSqZeroExt k k) (TrivSqZeroExt.inr 1) :=
    overMap_dualNumberFunction _ σ hσ
  refine Eq.trans (Eq.trans ?_ (hc (SchemeTorsor.infinitesimalPointHom g _
    (Bun.dualNumberFunction_mul_self t.toDeformation) s f))) ?_
  · rw [← translation_appTop]
    rfl
  · rw [hp, map_add, map_mul, AlgHom.commutes, ← globalMap_totalFunctions, ← globalMap_comp,
      hs, he]
    let T := toSpecSections (k := k) (TrivSqZeroExt k k)
    exact (((congrArg₂ (· + ·) (T.commutes _).symm
      (congrArg (T (TrivSqZeroExt.inr 1) * ·) (T.commutes _).symm)).trans
        (congrArg _ (map_mul T _ _).symm)).trans (map_add T _ _).symm).trans
          (congrArg T (by ext <;> simp [TrivSqZeroExt.algebraMap_eq_inl]))

section SpecialLinear

/-- For `SL₂` on a point some translation commutes with the action and moves a point over the unit
by `!![1, ε; 0, 1]`. -/
theorem exists_unipotent_translation :
    ∃ (E : SchemeTorsor ((Spec (CommRingCat.of (HopfAlgebra.SpecialLinearFunctions ℚ 2))).asOver
        (Spec (CommRingCat.of ℚ))) (pointBase ℚ))
      (t : TrivialDeformation (M := ℚ) Bun.toBase (Bun.ofTorsor E))
      (s : Γ(E.adjointBundle, ⊤)) (σ : squareZeroBase ℚ ℚ ⟶ t.obj.torsor.tot)
      (γ : squareZeroBase ℚ ℚ ⟶ (Spec (CommRingCat.of
        (HopfAlgebra.SpecialLinearFunctions ℚ 2))).asOver (Spec (CommRingCat.of ℚ))),
      σ ≫ Bun.toDualNumbers t.toDeformation = 𝟙 _ ∧
      σ ≫ Bun.translateBySection t s = lift σ γ ≫ t.obj.torsor.act ∧
      (∀ i j, γ.left.appTop.hom ((Scheme.ΓSpecIso
          (CommRingCat.of (HopfAlgebra.SpecialLinearFunctions ℚ 2))).inv.hom
            (HopfAlgebra.SpecialLinearFunctions.entry ℚ 2 i j)) =
        toSpecSections (k := ℚ) (TrivSqZeroExt ℚ ℚ)
          (TrivSqZeroExt.inl ((1 : Matrix (Fin 2) (Fin 2) ℚ) i j) +
            TrivSqZeroExt.inr (!![0, 1; 0, 0] i j))) ∧
      t.obj.torsor.act ≫ Bun.translateBySection t s =
        lift (fst _ _ ≫ Bun.translateBySection t s) (snd _ _) ≫ t.obj.torsor.act := by
  obtain ⟨ξ, hξ⟩ := StatementNotions.exists_offDiagonal_tangent 1 0
  obtain ⟨E, e, φ, s, -, he, hs, -⟩ := StatementNotions.exists_trivial_pair ξ ξ
  obtain ⟨t⟩ := nonempty_trivialDeformation ℚ (Bun.ofTorsor E) rfl
  obtain ⟨σ, hσ, hσe⟩ := exists_section t e
  have hval : ∀ f, globalMap (σ ≫ t.retraction.map.hom ≫
      E.pullbackFst (fst (pointBase ℚ) (Bun.ofTorsor E).base))
        (totalFunctions E (sectionForm (E.sectionFunction s) f)) =
          algebraMap ℚ _ (HopfAlgebra.PointDerivation.toForm ℚ _ ξ f) := fun f => by
    have h1 : WithConv.toConv ((globalMap e).comp
        ((globalPointsEquiv E.tot).symm φ⁻¹).ofConv) = 1 := by
      refine (globalPointsEquiv (pointBase ℚ)).injective ?_
      rw [map_one, ← comp_globalPointsEquiv, MulEquiv.apply_symm_apply, GrpObj.comp_inv, he,
        inv_one]
    rw [hσe, globalMap_comp, hs]
    refine (congrArg (globalMap (squareZeroToPoint ℚ ℚ))
      (congrArg (fun g : WithConv (HopfAlgebra.SpecialLinearFunctions ℚ 2 →ₐ[ℚ]
        globalFunctions (pointBase ℚ)) => g.ofConv (HopfAlgebra.conjugatedForm ξ f)) h1)).trans ?_
    exact (congrArg (globalMap (squareZeroToPoint ℚ ℚ))
      (congrArg (algebraMap ℚ _) (StatementNotions.counit_conjugatedForm ξ f))).trans
        (AlgHom.commutes _ _)
  obtain ⟨γ, hγ, hγv⟩ := translateBySection_value t s ξ σ hσ hval
  have : CompactSpace (pointBase ℚ).left :=
    inferInstanceAs (CompactSpace (Spec (CommRingCat.of ℚ)))
  have : QuasiSeparatedSpace (pointBase ℚ).left :=
    inferInstanceAs (QuasiSeparatedSpace (Spec (CommRingCat.of ℚ)))
  refine ⟨E, t, s, σ, γ, hσ, hγ, fun i j => ?_, act_translateBySection t s⟩
  rw [hγv, hξ, show Coalgebra.counit (R := ℚ) (HopfAlgebra.SpecialLinearFunctions.entry ℚ 2 i j) =
    (1 : Matrix (Fin 2) (Fin 2) ℚ) i j from
      HopfAlgebra.SpecialLinearFunctions.counitAlg_entry ℚ 2 i j]

end SpecialLinear

section MultiplicativeGroup

open HopfAlgebra TensorProduct

/-- The derivative at one in the coordinate of the multiplicative group. -/
def gmTangent : PointDerivation ℚ (LaurentPolynomial ℚ) :=
  PointDerivation.mk (Finsupp.linearCombination ℚ (fun n : ℤ => (n : ℚ)) ∘ₗ
    (AddMonoidAlgebra.coeffLinearEquiv ℚ).toLinearMap) fun a b => by
    induction a using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add x y hx hy => simp only [add_mul, map_add, hx, hy]; ring
    | single m c =>
      induction b using AddMonoidAlgebra.induction_linear with
      | zero => simp
      | add x y hx hy => simp only [mul_add, map_add, hx, hy]; ring
      | single n d =>
        rw [AddMonoidAlgebra.single_mul_single]
        simp [-LaurentPolynomial.single_eq_C_mul_T]
        ring

/-- For the multiplicative group some section of the adjoint bundle moves the points of every
trivial deformation of a bundle with a rational point. -/
theorem exists_translateBySection_ne_id {X : Over (Spec (CommRingCat.of ℚ))}
    {E : SchemeTorsor ((Spec (CommRingCat.of (LaurentPolynomial ℚ))).asOver
      (Spec (CommRingCat.of ℚ))) X} (e : pointBase ℚ ⟶ E.tot)
    (t : TrivialDeformation (M := ℚ) Bun.toBase (Bun.ofTorsor E)) :
    ∃ s : Γ(E.adjointBundle, ⊤), Bun.translateBySection t s ≠ 𝟙 _ := by
  let s : Γ(E.adjointBundle, ⊤) := ⟨_, one_tmul_mem_equivariantSections X.hom E.proj.left
    E.schemeAct E.schemeAct_proj (adjointComodule ℚ (LaurentPolynomial ℚ))
    (adjointCoact_of_isCocomm gmTangent) ⊤⟩
  refine ⟨s, fun h => ?_⟩
  obtain ⟨σ, hσ, -⟩ := exists_section t e
  apply dualNumberFunction_ne_zero t.toDeformation σ hσ
  have h1 := ((translateBySection_eq_id_iff t s).1 h).trans
    (infinitesimalTranslation_zero
      (t.retraction.map.hom ≫ E.pullbackFst (fst X (Bun.ofTorsor E).base))
      (Bun.dualNumberFunction t.toDeformation)
      (Bun.dualNumberFunction_mul_self t.toDeformation)).symm
  have h2 := congrArg (fun f => f.left.appTop.hom
    ((Scheme.ΓSpecIso (CommRingCat.of (LaurentPolynomial ℚ))).inv.hom
      (LaurentPolynomial.T 1))) h1
  have h3 := (translation_appTop _ _ _ s _).symm.trans
    (h2.trans (translation_appTop _ _ _ (0 : Γ(E.adjointBundle, ⊤)) _))
  have hs : SchemeTorsor.sectionFunction E s = 1 ⊗ₜ[ℚ] gmTangent := rfl
  have h0 : SchemeTorsor.sectionFunction E (0 : Γ(E.adjointBundle, ⊤)) = 0 := rfl
  simp [SchemeTorsor.infinitesimalPointHom, hs, h0, gmTangent, LaurentPolynomial.T,
    -LaurentPolynomial.single_eq_C_mul_T] at h3
  exact left_eq_add.mp h3.symm

/-- Some automorphism given by a section of the adjoint bundle is not the identity: on the trivial
bundle of the multiplicative group on a point. -/
theorem exists_nontrivial_translation :
    ∃ (E : SchemeTorsor ((Spec (CommRingCat.of (LaurentPolynomial ℚ))).asOver
        (Spec (CommRingCat.of ℚ))) (pointBase ℚ))
      (t : TrivialDeformation (M := ℚ) Bun.toBase (Bun.ofTorsor E))
      (s : Γ(E.adjointBundle, ⊤)), Bun.translateBySection t s ≠ 𝟙 _ := by
  let G := (Spec (CommRingCat.of (LaurentPolynomial ℚ))).asOver (Spec (CommRingCat.of ℚ))
  have : Flat G.hom := (HasRingHomProperty.Spec_iff (P := @Flat)).2
    (RingHom.flat_algebraMap_iff.2 inferInstance)
  have : LocallyOfFinitePresentation G.hom :=
    (HasRingHomProperty.Spec_iff (P := @LocallyOfFinitePresentation)).2
      (RingHom.finitePresentation_algebraMap.2
        (Algebra.FinitePresentation.of_finiteType.1 inferInstance))
  let E := SchemeTorsor.trivial G (pointBase ℚ)
  obtain ⟨t⟩ := nonempty_trivialDeformation ℚ (Bun.ofTorsor E) rfl
  obtain ⟨s, hs⟩ := exists_translateBySection_ne_id (E := E) (lift (𝟙 (pointBase ℚ)) 1) t
  exact ⟨E, t, s, hs⟩

end MultiplicativeGroup

end ClassicalLanglands.BunDeformationSanity

end
