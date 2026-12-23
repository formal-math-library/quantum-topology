/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.ClassicalLanglands.AffineGrassmannian.BeauvilleLaszlo
import Canon.Lemmas.ClassicalLanglands.AffineGrassmannian.DiscModuli
import Canon.Lemmas.ClassicalLanglands.AffineGrassmannian.Moduli
import Canon.Lemmas.ClassicalLanglands.BasicLineBundle.GrassmannianRigid
import Canon.Lemmas.ClassicalLanglands.BeilinsonDrinfeld.PointSheaf
import Canon.Lemmas.ClassicalLanglands.Convolution.Twisted.Surjective
import Canon.Lemmas.ClassicalLanglands.SquareRoot.BigCell

/-!
# Projective pieces of the affine Grassmannian of a curve

The affine Grassmannian of a reductive group is a union of projective schemes.  Each of them carries
a bundle with a trivialisation away from the point to which every other family has at most one map.
Some of them are infinite, because a root subgroup gives loops `u(c/t)` in different classes.

## Main results

* `ClassicalLanglands.FamilyClass.exists_map_eq`: classes over the algebras over a scheme glue.
* `ClassicalLanglands.CurveGrassmannian.exists_subsingleton_hom`: subschemes of the Grassmannian.
* `ClassicalLanglands.CurveGrassmannian.exists_infinite`: an infinite projective subscheme.
-/

noncomputable section

universe u v

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Opposite AlgebraicGeometry
open BeilinsonDrinfeldGrassmannian HopfAlgebra

namespace ClassicalLanglands

variable {k : Type u} [Field k] {X Z : Over (Spec (CommRingCat.of k))}

/-- Two affine schemes over a separated one have an affine fibre product. -/
theorem exists_isPullback_algSpec [IsSeparated Z.hom] {A B : CommAlgCat.{u} k}
    (a : (algSpec (.of k)).obj (op A) ⟶ Z) (b : (algSpec (.of k)).obj (op B) ⟶ Z) :
    ∃ (C : CommAlgCat.{u} k) (p : (algSpec (.of k)).obj (op C) ⟶ (algSpec (.of k)).obj (op A))
      (q : (algSpec (.of k)).obj (op C) ⟶ (algSpec (.of k)).obj (op B)), IsPullback p q a b := by
  have : IsAffineHom (b.left ≫ Z.hom) := by
    rw [Over.w b]
    exact inferInstanceAs (IsAffineHom (Spec.map _))
  have : IsAffineHom b.left := .of_comp b.left Z.hom
  have : IsAffine ((algSpec (.of k)).obj (op A)).left := inferInstanceAs (IsAffine (Spec _))
  have h : IsPullback (pullback.fst a b).left (pullback.snd a b).left a.left b.left :=
    (IsPullback.of_hasPullback a b).map (Over.forget _)
  obtain ⟨C, ⟨e⟩⟩ := (essImage_algSpec (R := .of k) (G := pullback a b)).2 (.of_isPullback h)
  exact ⟨C.unop, e.hom ≫ pullback.fst a b, e.hom ≫ pullback.snd a b,
    .of_iso_pullback ⟨by simp [pullback.condition]⟩ e rfl rfl⟩

/-- A compact scheme has a finite cover by affine schemes. -/
theorem exists_isOpenFamily_algSpec [CompactSpace Z.left] :
    ∃ (L : Type u) (_ : Finite L) (R : L → CommAlgCat.{u} k)
      (j : ∀ l, (algSpec (.of k)).obj (op (R l)) ⟶ Z), IsOpenFamily j := by
  let 𝒰 := Z.left.affineCover.finiteSubcover
  have key (i) : ∃ (R : CommAlgCat.{u} k) (j : (algSpec (.of k)).obj (op R) ⟶ Z),
      IsOpenImmersion j.left ∧ ∀ y, ∃ z, j.left z = 𝒰.f i y := by
    obtain ⟨R, ⟨e⟩⟩ := (essImage_algSpec (R := .of k) (G := Over.mk (𝒰.f i ≫ Z.hom))).2
      (inferInstanceAs (IsAffine (𝒰.X i)))
    have : IsIso e.hom.left := inferInstanceAs (IsIso ((Over.forget _).map e.hom))
    refine ⟨R.unop, e.hom ≫ (Over.homMk (𝒰.f i) rfl : Over.mk (𝒰.f i ≫ Z.hom) ⟶ Z),
      inferInstanceAs (IsOpenImmersion (e.hom.left ≫ 𝒰.f i)), fun y => ⟨e.inv.left y, ?_⟩⟩
    have h : e.inv.left ≫ e.hom.left = 𝟙 _ := congrArg (·.left) e.inv_hom_id
    exact congrArg (𝒰.f i) (congrArg (fun f : 𝒰.X i ⟶ 𝒰.X i => f y) h)
  choose R j hj₁ hj₂ using key
  exact ⟨_, inferInstanceAs (Finite 𝒰.I₀), R, j, hj₁, fun z => by
    obtain ⟨i, y, rfl⟩ := 𝒰.exists_eq z
    exact ⟨i, hj₂ i y⟩⟩

/-- Maps from a scheme are determined by their restrictions to affine schemes. -/
theorem hom_ext_algSpec {W : Over (Spec (CommRingCat.of k))} {f g : W ⟶ Z}
    (h : ∀ (R : CommAlgCat.{u} k) (v : (algSpec (.of k)).obj (op R) ⟶ W), v ≫ f = v ≫ g) :
    f = g := by
  refine Over.OverMorphism.ext (W.left.affineCover.hom_ext _ _ fun i => ?_)
  obtain ⟨R, ⟨e⟩⟩ := (essImage_algSpec (R := .of k)
    (G := Over.mk (W.left.affineCover.f i ≫ W.hom))).2
      (inferInstanceAs (IsAffine (W.left.affineCover.X i)))
  exact congrArg (·.left) ((cancel_epi e.hom).1 ((Category.assoc _ _ _).symm.trans
    ((h R.unop (e.hom ≫ (Over.homMk (W.left.affineCover.f i) rfl : Over.mk _ ⟶ W))).trans
      (Category.assoc _ _ _))))

variable [IsSeparated X.hom] (x : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X)
  (G : Over (Spec (CommRingCat.of k))) [GrpObj G]

/-- The isomorphism classes over `S` of bundles with a trivialisation away from `x`. -/
abbrev FamilyClass (S : Over (Spec (CommRingCat.of k))) : Type (u + 1) :=
  TrivialisedTorsor.Class G (openInclusion (punctureAt x S))

variable {x G} {S S' S'' : Over (Spec (CommRingCat.of k))}

namespace FamilyClass

open CurveGrassmannian (punctureAt_eq_preimage)

/-- The inverse image of a class. -/
def map (c : FamilyClass x G S) (f : S' ⟶ S) : FamilyClass x G S' :=
  c.pullbackOpen (X ◁ f) (punctureAt_eq_preimage f).le

theorem map_map (c : FamilyClass x G S) (f : S' ⟶ S) (g : S'' ⟶ S') :
    (c.map f).map g = c.map (g ≫ f) :=
  (TrivialisedTorsor.Class.pullbackOpen_pullbackOpen _ _ _ _ _).trans
    (TrivialisedTorsor.Class.pullbackOpen_congr c (whiskerLeft_comp X g f).symm _)

variable (ι : (Scheme.schemePoints (.of k)).obj Z ⋙ uliftFunctor.{u + 1} ⟶ pointGrassmannian x G)

/-- A natural family of classes is compatible with all maps of spectra. -/
theorem map_app {R R' : CommAlgCat.{u} k} (a : (algSpec (.of k)).obj (op R) ⟶ Z)
    (f : (algSpec (.of k)).obj (op R') ⟶ (algSpec (.of k)).obj (op R))
    {b : (algSpec (.of k)).obj (op R') ⟶ Z} (h : f ≫ a = b) :
    FamilyClass.map (S := (algSpec (.of k)).obj (op R)) (ι.app R ⟨a⟩) f = ι.app R' ⟨b⟩ := by
  subst h
  obtain ⟨φ, rfl⟩ := (algSpec.fullyFaithful (R := .of k)).map_surjective f
  exact (ConcreteCategory.congr_hom (ι.naturality φ.unop) ⟨a⟩).symm

variable [IsAffine G.left]

/-- Classes are determined on an open cover. -/
theorem ext_of_isOpenFamily (hS : IsFlatlyDense (punctureAt x S)) {L : Type v}
    {V : L → Over (Spec (CommRingCat.of k))} {j : ∀ l, V l ⟶ S} (h : IsOpenFamily j)
    {c c' : FamilyClass x G S} (hc : ∀ l, c.map (j l) = c'.map (j l)) : c = c' := by
  refine eq_of_pullbackOpen_openFamily hS (h.of_isPullback fun l =>
    BeilinsonDrinfeld.isPullback_whiskerLeft_snd X (j l)) fun l => ?_
  have e := congrArg (fun a => TrivialisedTorsor.Class.pullbackOpen a (𝟙 _)
    (punctureAt_eq_preimage (x := x) (j l)).ge) (hc l)
  exact (pullbackOpen_comp c (Category.id_comp _) _ _ le_rfl).symm.trans
    (e.trans (pullbackOpen_comp c' (Category.id_comp _) _ _ le_rfl))

variable [Flat G.hom] [LocallyOfFinitePresentation G.hom]

/-- Classes on a finite open cover which agree on the overlaps glue. -/
theorem exists_glue (hS : IsFlatlyDense (punctureAt x S)) {L : Type v} [Finite L]
    {V : L → Over (Spec (CommRingCat.of k))} {j : ∀ l, V l ⟶ S} (h : IsOpenFamily j)
    {D : L → L → Over (Spec (CommRingCat.of k))} {p : ∀ l m, D l m ⟶ V l} {q : ∀ l m, D l m ⟶ V m}
    (hD : ∀ l m, IsPullback (p l m) (q l m) (j l) (j m)) (c : ∀ l, FamilyClass x G (V l))
    (hc : ∀ l m, (c l).map (p l m) = (c m).map (q l m)) :
    ∃ d : FamilyClass x G S, ∀ l, d.map (j l) = c l := by
  have hD' (l m) : IsPullback (X ◁ p l m) (X ◁ q l m) (X ◁ j l) (X ◁ j m) := by
    refine IsPullback.of_bot ?_ ?_ (BeilinsonDrinfeld.isPullback_whiskerLeft_snd X (j m))
    · rw [whiskerLeft_snd, whiskerLeft_snd]
      exact (BeilinsonDrinfeld.isPullback_whiskerLeft_snd X _).paste_vert (hD l m)
    · rw [← MonoidalCategory.whiskerLeft_comp, ← MonoidalCategory.whiskerLeft_comp, (hD l m).w]
  refine (exists_pullbackOpen_openFamily hS (h.of_isPullback fun l =>
    BeilinsonDrinfeld.isPullback_whiskerLeft_snd X (j l)) hD'
    (fun l => (c l).pullbackOpen (𝟙 _) (punctureAt_eq_preimage (x := x) (j l)).ge)
    fun l m => ?_).imp fun d hd l => ?_
  · have e := congrArg (fun a => TrivialisedTorsor.Class.pullbackOpen a (𝟙 _)
      (show (X ◁ p l m).left ⁻¹ᵁ ((X ◁ j l).left ⁻¹ᵁ punctureAt x S) ≤ punctureAt x (D l m) by
        rw [← punctureAt_eq_preimage, ← punctureAt_eq_preimage])) (hc l m)
    refine (pullbackOpen_comp (c l) (Category.comp_id _) _ _ ?_).trans (Eq.trans ?_
      (e.trans (Eq.trans ?_ (pullbackOpen_comp (c m) (Category.comp_id _) _ _ ?_).symm)))
    · rw [← punctureAt_eq_preimage]
    · exact (pullbackOpen_comp (c l) (Category.id_comp _) _ _ _).symm
    · exact pullbackOpen_comp (c m) (Category.id_comp _) _ _ _
    · rw [← punctureAt_eq_preimage, ← punctureAt_eq_preimage, ← punctureAt_eq_preimage]
  · have e := congrArg (fun a => TrivialisedTorsor.Class.pullbackOpen a (𝟙 _)
      (punctureAt_eq_preimage (x := x) (j l)).le) (hd l)
    refine (pullbackOpen_comp d (Category.id_comp _) _ _ _).symm.trans (e.trans ?_)
    exact (pullbackOpen_comp (c l) (Category.id_comp _) _ _ le_rfl).trans
      (TrivialisedTorsor.Class.pullbackOpen_id _ _)

/-- A natural family of classes over the points of a scheme in algebras comes from one class over
the scheme. -/
theorem exists_map_eq [IsSeparated Z.hom] [QuasiCompact Z.hom]
    (hx : ∀ S, IsFlatlyDense (punctureAt x S)) :
    ∃ d : FamilyClass x G Z, ∀ (R : CommAlgCat.{u} k) (a : (algSpec (.of k)).obj (op R) ⟶ Z),
      d.map a = ι.app R ⟨a⟩ := by
  have : CompactSpace Z.left := QuasiCompact.compactSpace_of_compactSpace Z.hom
  obtain ⟨L, _, R, j, hj⟩ := exists_isOpenFamily_algSpec (Z := Z)
  choose C p q hP using fun l m => exists_isPullback_algSpec (j l) (j m)
  obtain ⟨d, hd⟩ := exists_glue (hx Z) hj hP (fun i => ι.app (R i) ⟨j i⟩) fun l m =>
    (map_app ι _ _ (hP l m).w).trans (map_app ι _ _ rfl).symm
  refine ⟨d, fun A a => ?_⟩
  choose C p q hP using fun l => exists_isPullback_algSpec a (j l)
  refine ext_of_isOpenFamily (hx _) (hj.of_isPullback hP) fun l => ?_
  rw [map_map, (hP l).w, ← map_map, hd]
  exact (map_app ι _ _ (hP l).w.symm).trans (map_app ι _ _ rfl).symm

end FamilyClass

/-- **A scheme in the affine Grassmannian**: if the points of `Z` in algebras inject into the
classes of bundles with a trivialisation, there is a family over `Z` to which every family has at
most one map. -/
theorem CurveGrassmannian.exists_subsingleton_hom [LocallyOfFiniteType X.hom]
    {t : X.left.presheaf.stalk (ratPointImage x)} (ht : IsUniformizerAt x t) [IsAffine G.left]
    [Flat G.hom] [LocallyOfFinitePresentation G.hom] [IsSeparated Z.hom] [QuasiCompact Z.hom]
    (ι : (Scheme.schemePoints (.of k)).obj Z ⋙ uliftFunctor.{u + 1} ⟶ pointGrassmannian x G)
    (hι : ∀ R, Function.Injective (ι.app R)) :
    ∃ z : CurveGrassmannian x G, z.bundle.base = Z ∧ ∀ w, Subsingleton (w ⟶ z) := by
  obtain ⟨d, hd⟩ := FamilyClass.exists_map_eq ι (ht.isFlatlyDense_punctureAt ·)
  obtain ⟨b, rfl⟩ := TrivialisedTorsor.exists_toClass_eq d
  refine ⟨ofTorsor b, rfl, fun w => ⟨fun f g => Hom.ext_base ht (hom_ext_algSpec fun R v => ?_)⟩⟩
  refine congrArg ULift.down (hι R ((hd R _).symm.trans (Eq.trans ?_ (hd R _))))
  rw [← FamilyClass.map_map, ← FamilyClass.map_map]
  exact congrArg (FamilyClass.map · v)
    (((exists_hom_iff _).1 ⟨f, rfl⟩).trans ((exists_hom_iff _).1 ⟨g, rfl⟩).symm)

variable {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FinitePresentation k H]
  {Λ : Type*} [AddCommGroup Λ] {torus : H →ₐc[k] AddMonoidAlgebra k Λ} {α : Λ}
  {u : H →ₐ[k] Polynomial k}

open scoped MonObj in
/-- The loops `u(c/t)` in a root subgroup have different classes. -/
theorem eq_of_loopTorsorClass_rootPoint (hu : IsRootHom (torus : H →ₐ[k] AddMonoidAlgebra k Λ) α u)
    {c c' : k} (h : loopTorsorClass k H (.of k k) (rootPoint u (HahnSeries.single (-1 : ℤ) c)) =
      loopTorsorClass k H (.of k k) (rootPoint u (HahnSeries.single (-1 : ℤ) c'))) : c = c' := by
  obtain ⟨g, hg⟩ := TrivialisedTorsor.toClass_ofSection_eq_iff.1 h
  obtain ⟨g, rfl⟩ := algHomEquivSpec.surjective g
  have e : rootPoint u (HahnSeries.single (-1 : ℤ) (c - c')) =
      (rootPoint u (HahnSeries.single (-1 : ℤ) c'))⁻¹ *
        rootPoint u (HahnSeries.single (-1 : ℤ) c) := by
    rw [eq_inv_mul_iff_mul_eq, ← hu.rootPoint_add]
    congr 1
    exact (map_add (HahnSeries.single.addMonoidHom (-1 : ℤ)) c' (c - c')).symm.trans
      (by rw [add_sub_cancel]; rfl)
  have h₁ : loopSection k H (.of k k) (ArcGroup.toLoopGroup k H k (Points.ofAlgHom k H g)) =
      loopSection k H (.of k k) (rootPoint u (HahnSeries.single (-1 : ℤ) (c - c'))) := by
    rw [← mul_left_inj (loopSection k H (.of k k) (rootPoint u (HahnSeries.single (-1 : ℤ) c))⁻¹),
      ← loopSection_mul, ← loopSection_mul, e, mul_inv_cancel_right, ← hg, loopSection_mul,
      loopSection_toLoopGroup]
    exact congrArg (· * _) (congrArg (fun g => _ ≫ algHomEquivSpec g) (Points.toAlgHom_ofAlgHom g))
  obtain ⟨f, hf⟩ := hu.1 Polynomial.X
  have h₂ : (ArcGroup.toLoopGroup k H k (Points.ofAlgHom k H g)).toAlgHom f =
      HahnSeries.ofPowerSeries ℤ k (g f) := by
    rw [ArcGroup.toLoopGroup, Points.toAlgHom_pointsMap, Points.toAlgHom_ofAlgHom]
    rfl
  have h₃ : (rootPoint u (HahnSeries.single (-1 : ℤ) (c - c'))).toAlgHom f =
      HahnSeries.single (-1 : ℤ) (c - c') := by
    rw [rootPoint, Points.toAlgHom_ofAlgHom, AlgHom.comp_apply, hf, Polynomial.aeval_X]
  have h₄ := congrArg (fun s : LaurentSeries k => s.coeff (-1))
    (h₂.symm.trans ((DFunLike.congr_fun (algHomEquivSpec.injective h₁) f).trans h₃))
  rw [HahnSeries.coeff_single_same, PowerSeries.coeff_coe, if_pos (by decide)] at h₄
  exact sub_eq_zero.1 h₄.symm

/-- **The affine Grassmannian contains an infinite projective scheme.** -/
theorem CurveGrassmannian.exists_infinite [IsAlgClosed k] [LocallyOfFiniteType X.hom]
    {t : X.left.presheaf.stalk (ratPointImage x)} (ht : IsUniformizerAt x t) (M : MatrixModel k H)
    (hu : IsRootHom (torus : H →ₐ[k] AddMonoidAlgebra k Λ) α u) :
    ∃ z : CurveGrassmannian x ((Spec (.of H)).asOver (Spec (.of k))),
      IsProper z.bundle.base.hom ∧ Infinite z.bundle.base.left ∧ ∀ w, Subsingleton (w ⟶ z) := by
  obtain ⟨Z, ι, hι, hZ⟩ :=
    M.exists_isIndPresentation_torsorGrassmannian M.torsorGrassmannianIso.symm
  obtain ⟨n, z, hz⟩ := hι.exists_preimage (.of k (Polynomial k)) (loopTorsorClass k H
    (.of k (Polynomial k)) (rootPoint u (HahnSeries.single (-1 : ℤ) Polynomial.X)))
  have : IsProper (Z.obj n).hom := by
    have := (hZ n).isProper
    rw [← Over.w (toUnit (Z.obj n))]
    exact inferInstanceAs (IsProper ((toUnit (Z.obj n)).left ≫ 𝟙 _))
  let ρ := restrictToDisc ((Spec (.of H)).asOver (Spec (CommRingCat.of k))) ht
  have hρ (R) : IsIso (ρ.app R) := (isIso_iff_bijective _).2 (ht.restrictToDisc_bijective M R)
  have : IsIso ρ := NatIso.isIso_of_isIso_app ρ
  have : IsAffine ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))).left :=
    inferInstanceAs (IsAffine (Spec _))
  obtain ⟨y, hy, hy'⟩ := exists_subsingleton_hom ht (ι n ≫ inv ρ) fun R =>
    ((isIso_iff_bijective ((inv ρ).app R)).1 inferInstance).1.comp (hι.injective n R)
  refine ⟨y, by rwa [hy], ?_, hy'⟩
  rw [hy]
  let v (c : k) : CommAlgCat.of k (Polynomial k) ⟶ CommAlgCat.of k k :=
    CommAlgCat.ofHom (Polynomial.aeval c)
  let p (c : k) : (algSpec (.of k)).obj (op (.of k k)) ⟶ Z.obj n :=
    (algSpec (.of k)).map (v c).op ≫ z.down
  refine Infinite.of_injective (fun c => (p c).left (IsLocalRing.closedPoint k)) fun c c' h => ?_
  have hw (c : k) : (p c).left ≫ (Z.obj n).hom = 𝟙 _ := (Over.w (p c)).trans (Spec.map_id (.of k))
  have hp : p c = p c' := Over.OverMorphism.ext
    (ext_of_apply_closedPoint_eq (Z.obj n).hom (hw c) (hw c') h)
  have key (c : k) : loopTorsorClass k H (.of k k) (rootPoint u (HahnSeries.single (-1 : ℤ) c)) =
      (ι n).app (.of k k) ⟨p c⟩ := by
    refine Eq.trans ?_ ((map_loopTorsorClass k H (v c) _).symm.trans
      ((congrArg ((torsorGrassmannian _).map (v c)) hz.symm).trans
        (ConcreteCategory.congr_hom ((ι n).naturality (v c)) z).symm))
    refine congrArg (loopTorsorClass k H (.of k k)) (Eq.trans ?_ (pointsMap_rootPoint _ u _).symm)
    congr 1
    refine HahnSeries.ext (funext fun m => ?_)
    change _ = Polynomial.aeval c (HahnSeries.coeff (HahnSeries.single (-1 : ℤ) Polynomial.X) m)
    rw [HahnSeries.coeff_single, HahnSeries.coeff_single]
    split_ifs <;> simp
  exact eq_of_loopTorsorClass_rootPoint hu ((key c).trans (hp ▸ (key c').symm))

end ClassicalLanglands
