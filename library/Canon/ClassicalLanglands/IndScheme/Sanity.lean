/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.ClassicalLanglands.IndScheme
import Canon.Lemmas.AlgebraicGeometry.Grassmannian.Scheme
import Canon.Lemmas.AlgebraicGeometry.SchemePointsHom
import Mathlib.Algebra.Field.ZMod
import Mathlib.AlgebraicGeometry.Morphisms.Finite
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.AlgebraicGeometry.ValuativeCriterion
import Mathlib.Analysis.Complex.Basic
import Mathlib.CategoryTheory.Limits.Constructions.Over.Basic
import Mathlib.CategoryTheory.Limits.Types.Filtered
import Mathlib.CategoryTheory.Limits.Types.Pullbacks
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.PowerSeries.Inverse

/-!
# Tests for projective maps, ind-schemes and ind-projective functors

Closed immersions and projective spaces are projective, projective maps are proper and the affine
line is not projective, nor is a finite map whose fibres have too many points for one projective
space.  A presentation is a colimit of functors of points along closed immersions.  Schemes and the
formal disc are ind-schemes; the formal disc is no scheme, and it is ind-projective over the point.
The points of an ind-scheme are determined after a field extension and a point lies in a member once
it does so generically; so square classes and a constant functor with two values are no ind-schemes.

Over the point ind-projective means that some presentation consists of closed subschemes of
projective spaces.  Ind-projective functors are stable under base change, so infinite projective
space is ind-projective over every scheme.  Their points extend over valuation rings, so the affine
line is not ind-projective over the point, nor over itself by the zero map.
-/

noncomputable section

universe u w

open CategoryTheory CategoryTheory.Limits Opposite

namespace AlgebraicGeometry.IndSchemeTests

section General

variable {k : CommRingCat.{u}}

/-- A projective map is proper. -/
theorem isProper_of_isProjectiveOver {Z Y : Over (Spec k)} {q : Z ⟶ Y} (h : IsProjectiveOver q) :
    IsProper q.left := by
  obtain ⟨n, i, hi, h⟩ := h
  have : IsProper (pullback.fst Y.hom (projectiveSpaceToBase n k)) :=
    inferInstance
  rw [← h]
  infer_instance

/-- A closed immersion is projective. -/
theorem isProjectiveOver_of_isClosedImmersion {Z Y : Over (Spec k)} (q : Z ⟶ Y)
    [IsClosedImmersion q.left] : IsProjectiveOver q := by
  obtain ⟨n, g, -, hg⟩ := exists_isImmersion_projectiveSpace (A := k) (𝟙 (Spec (.of k)))
  let s : Y.left ⟶ pullback Y.hom (projectiveSpaceToBase n k) :=
    pullback.lift (𝟙 _) (Y.hom ≫ g) (by rw [Category.id_comp, Category.assoc, hg]; exact (Category.comp_id _).symm)
  have hs : s ≫ pullback.fst _ _ = 𝟙 _ := pullback.lift_fst _ _ _
  have : IsClosedImmersion (s ≫ pullback.fst Y.hom (projectiveSpaceToBase n k)) := by
    rw [hs]; infer_instance
  have : IsSeparated (pullback.fst Y.hom (projectiveSpaceToBase n k)) :=
    inferInstance
  have : IsClosedImmersion s :=
    IsClosedImmersion.of_comp s (pullback.fst Y.hom (projectiveSpaceToBase n k))
  exact ⟨n, q.left ≫ s, inferInstance, by rw [Category.assoc, hs, Category.comp_id]⟩

/-- Projective space of every dimension over `Y` is projective over `Y`. -/
theorem isProjectiveOver_projectiveSpace (Y : Over (Spec k)) (n : ℕ) :
    IsProjectiveOver (Over.homMk (pullback.fst Y.hom (projectiveSpaceToBase n k)) :
      Over.mk (pullback.fst Y.hom (projectiveSpaceToBase n k) ≫ Y.hom) ⟶ Y) :=
  ⟨n, 𝟙 _, inferInstance, Category.id_comp _⟩

/-- Projective maps are stable under base change. -/
theorem isProjectiveOver_of_isPullback {Z Y Z' Y' : Over (Spec k)} {q : Z ⟶ Y} {q' : Z' ⟶ Y'}
    {f : Z' ⟶ Z} {g : Y' ⟶ Y} (h : IsPullback f q' q g) (hq : IsProjectiveOver q) :
    IsProjectiveOver q' := by
  obtain ⟨n, i, hi, hiq⟩ := hq
  have h' : IsPullback f.left q'.left q.left g.left := h.map (Over.forget _)
  let b : pullback Y'.hom (projectiveSpaceToBase n k) ⟶
      pullback Y.hom (projectiveSpaceToBase n k) :=
    pullback.lift (pullback.fst _ _ ≫ g.left) (pullback.snd _ _)
      (by rw [Category.assoc, Over.w, pullback.condition])
  have hb : IsPullback b (pullback.fst _ _) (pullback.fst _ _) g.left := by
    refine IsPullback.of_right ?_ (pullback.lift_fst _ _ _)
      (IsPullback.of_hasPullback Y.hom (projectiveSpaceToBase n k)).flip
    rw [pullback.lift_snd, Over.w]
    exact (IsPullback.of_hasPullback Y'.hom (projectiveSpaceToBase n k)).flip
  let i' : Z'.left ⟶ pullback Y'.hom (projectiveSpaceToBase n k) :=
    hb.lift (f.left ≫ i) q'.left (by rw [Category.assoc, hiq, h'.w])
  have hi' : IsPullback f.left i' i b := by
    refine IsPullback.of_bot ?_ (hb.lift_fst _ _ _).symm hb
    rwa [hb.lift_snd, hiq]
  exact ⟨n, i', MorphismProperty.of_isPullback hi' hi, hb.lift_snd _ _ _⟩

/-- The functors of points of a system of schemes. -/
abbrev pointsSystem {J : Type u} [SmallCategory J] (Z : J ⥤ Over (Spec k)) :
    J ⥤ CommAlgCat.{u} k ⥤ Type (max u w) :=
  Z ⋙ Scheme.schemePoints k ⋙ (Functor.whiskeringRight _ _ _).obj uliftFunctor.{w}

/-- **Schemes present a functor when it is their filtered colimit along closed immersions.** -/
theorem isIndPresentation_iff_isColimit {J : Type u} [SmallCategory J] [IsFiltered J]
    {Z : J ⥤ Over (Spec k)} (c : Cocone (pointsSystem.{u, w} Z)) :
    IsIndPresentation.{u, w} (F := c.pt) Z c.ι.app ↔
      (∀ ⦃i j : J⦄ (a : i ⟶ j), IsClosedImmersion (Z.map a).left) ∧ Nonempty (IsColimit c) := by
  let ev (R : CommAlgCat.{u} k) := (evaluation (CommAlgCat.{u} k) (Type (max u w))).obj R
  constructor
  · intro h
    refine ⟨h.isClosedImmersion, ⟨evaluationJointlyReflectsColimits c fun R =>
      Types.FilteredColimit.isColimitOf' _ _ (fun x => ?_) fun j x y e => ?_⟩⟩
    · obtain ⟨j, z, hz⟩ := h.exists_preimage R x
      exact ⟨j, z, hz.symm⟩
    · exact ⟨j, 𝟙 j, congrArg _ (h.injective j R e)⟩
  · rintro ⟨hZ, ⟨hc⟩⟩
    have hR (R : CommAlgCat.{u} k) : IsColimit ((ev R).mapCocone c) :=
      isColimitOfPreserves (ev R) hc
    refine ⟨hZ, fun i j a => c.w a, fun j R => ?_, fun R x => ?_⟩
    · rintro ⟨s⟩ ⟨t⟩ e
      obtain ⟨l, a, h⟩ := (Types.FilteredColimit.isColimit_eq_iff' (hR R) (i := j) ⟨s⟩ ⟨t⟩).1 e
      have := hZ a
      have h' : s ≫ Z.map a = t ≫ Z.map a := congrArg ULift.down h
      exact congrArg ULift.up (Over.OverMorphism.ext ((cancel_mono (Z.map a).left).1
        (congrArg CommaMorphism.left h')))
    · exact Types.jointly_surjective_of_isColimit (hR R) x

/-- A scheme, as a constant system, presents its points. -/
theorem isIndPresentation_const (Z : Over (Spec k)) :
    IsIndPresentation.{u, w} (F := (Scheme.schemePoints k).obj Z ⋙ uliftFunctor.{w})
      ((Functor.const (Discrete PUnit.{u + 1})).obj Z) fun _ => 𝟙 _ where
  isClosedImmersion _ _ _ := inferInstanceAs (IsClosedImmersion (𝟙 Z.left))
  naturality _ _ _ := by simp only [Functor.const_obj_map]; simp
  injective _ _ := fun _ _ h => h
  exists_preimage _ x := ⟨⟨⟨⟩⟩, x, rfl⟩

/-- The points of a scheme form an ind-scheme. -/
theorem isIndScheme_points (Z : Over (Spec k)) :
    IsIndSchemeOnAlgebras.{u, w} ((Scheme.schemePoints k).obj Z ⋙ uliftFunctor.{w}) :=
  ⟨_, _, inferInstance, _, _, isIndPresentation_const Z⟩

/-- The points of a projective scheme over `Y` form an ind-projective functor over `Y`. -/
theorem isIndProjective_points {Z Y : Over (Spec k)} (q : Z ⟶ Y) (hq : IsProjectiveOver q) :
    IsIndProjectiveOnAlgebras.{u, w} (Functor.whiskerRight ((Scheme.schemePoints k).map q)
      uliftFunctor.{w}) :=
  ⟨_, _, inferInstance, _, _, isIndPresentation_const Z,
    fun _ => ⟨q, hq, (Category.id_comp _).symm⟩⟩

variable {F : CommAlgCat.{u} k ⥤ Type (max u w)} {J : Type u} [SmallCategory J] [IsFiltered J]
  {Z : J ⥤ Over (Spec k)} {ι : ∀ j, (Scheme.schemePoints k).obj (Z.obj j) ⋙ uliftFunctor.{w} ⟶ F}

/-- A point of a scheme as a point of its lifted functor of points. -/
abbrev point {R : CommAlgCat.{u} k} {W : Over (Spec k)} (s : (algSpec k).obj (op R) ⟶ W) :
    ((Scheme.schemePoints k).obj W ⋙ uliftFunctor.{w}).obj R :=
  ULift.up s

/-- A map from a functor of points commutes with restriction of points. -/
theorem app_comp {W : Over (Spec k)} (τ : (Scheme.schemePoints k).obj W ⋙ uliftFunctor.{w} ⟶ F)
    {R S : CommAlgCat.{u} k} (f : R ⟶ S) (s : (algSpec k).obj (op R) ⟶ W) :
    τ.app S (point ((algSpec k).map f.op ≫ s)) = F.map f (τ.app R (point s)) :=
  ConcreteCategory.congr_hom (C := Type (max u w)) (τ.naturality f) (point s)

/-- A point of a member is the same in every larger member. -/
theorem app_map (hP : IsIndPresentation Z ι) {i l : J} (a : i ⟶ l) {R : CommAlgCat.{u} k}
    (s : (algSpec k).obj (op R) ⟶ Z.obj i) :
    (ι l).app R (point (s ≫ Z.map a)) = (ι i).app R (point s) :=
  ConcreteCategory.congr_hom (C := Type (max u w))
    (NatTrans.congr_app (hP.naturality a) R) (point s)

/-- Two points of members that agree in the functor agree in every common member. -/
theorem eq_of_app_eq (hP : IsIndPresentation Z ι) {R : CommAlgCat.{u} k} {i j l : J} (a : i ⟶ l)
    (b : j ⟶ l) (s : (algSpec k).obj (op R) ⟶ Z.obj i) (t : (algSpec k).obj (op R) ⟶ Z.obj j)
    (h : (ι i).app R (point s) = (ι j).app R (point t)) : s ≫ Z.map a = t ≫ Z.map b := by
  exact congrArg ULift.down
    (hP.injective l R (((app_map hP a s).trans h).trans (app_map hP b t).symm))

/-- Along an injective map of algebras, a point lies in a member once its image does: the members
are closed. -/
theorem exists_preimage_of_injective (hP : IsIndPresentation Z ι) {R S : CommAlgCat.{u} k}
    (f : R ⟶ S) (hf : Function.Injective f) (j : J) (x : F.obj R)
    (z : (algSpec k).obj (op S) ⟶ Z.obj j) (hz : (ι j).app S (point z) = F.map f x) :
    ∃ z', (ι j).app R z' = x := by
  obtain ⟨i, ⟨z₀⟩, hz₀⟩ := hP.exists_preimage R x
  have hnat := app_comp (ι i) f z₀
  have key : ((algSpec k).map f.op ≫ z₀) ≫ Z.map (IsFiltered.leftToMax i j) =
      z ≫ Z.map (IsFiltered.rightToMax i j) :=
    eq_of_app_eq hP _ _ _ _ (hnat.trans ((congrArg (F.map f) hz₀).trans hz.symm))
  let m := (Z.map (IsFiltered.rightToMax i j)).left
  let n := (z₀ ≫ Z.map (IsFiltered.leftToMax i j)).left
  have : IsClosedImmersion m := hP.isClosedImmersion _
  let g := pullback.lift (f := m) (g := n) z.left ((algSpec k).map f.op).left
    (congrArg CommaMorphism.left (key.symm.trans (Category.assoc _ _ _)))
  have : IsClosedImmersion (pullback.snd m n) := inferInstance
  have : IsAffine (unop ((algSpec k).rightOp.obj R)).left := inferInstanceAs (IsAffine (Spec (.of R)))
  have hinj : Function.Injective (pullback.snd m n).appTop := by
    have h : ((algSpec k).map f.op).left.appTop =
        (pullback.snd m n).appTop ≫ g.appTop := by
      rw [← Scheme.Hom.comp_appTop]
      exact congrArg Scheme.Hom.appTop (pullback.lift_snd _ _ _).symm
    have h' : Function.Injective ((algSpec k).map f.op).left.appTop := by
      change Function.Injective (Spec.map (CommRingCat.ofHom f.hom.toRingHom)).appTop
      intro a b hab
      have hn := Scheme.ΓSpecIso_naturality (CommRingCat.ofHom f.hom.toRingHom)
      have e := congrArg (fun c => (Scheme.ΓSpecIso (CommRingCat.of S)).hom c) hab
      refine (Scheme.ΓSpecIso (CommRingCat.of R)).commRingCatIsoToRingEquiv.injective (hf ?_)
      exact (ConcreteCategory.congr_hom hn a).symm.trans
        (e.trans (ConcreteCategory.congr_hom hn b))
    rw [h] at h'
    exact fun a b hab => h' (congrArg g.appTop hab)
  have := IsClosedImmersion.isIso_of_injective_of_isAffine hinj
  let z' : (algSpec k).obj (op R) ⟶ Z.obj j :=
    Over.homMk (inv (pullback.snd m n) ≫ pullback.fst m n) (by
      rw [Category.assoc, IsIso.inv_comp_eq, ← Over.w (Z.map (IsFiltered.rightToMax i j)),
        pullback.condition_assoc]
      exact congrArg (_ ≫ ·) (Over.w (z₀ ≫ Z.map (IsFiltered.leftToMax i j))))
  have hz' : z' ≫ Z.map (IsFiltered.rightToMax i j) = z₀ ≫ Z.map (IsFiltered.leftToMax i j) :=
    Over.OverMorphism.ext (by simp [z', m, n, pullback.condition])
  refine ⟨point z', ?_⟩
  exact (app_map hP (IsFiltered.rightToMax i j) z').symm.trans
    ((congrArg (fun t => (ι (IsFiltered.max i j)).app R (point t)) hz').trans
      ((app_map hP _ z₀).trans hz₀))

/-- Points of an ind-scheme are determined after an extension of fields. -/
theorem map_injective_of_isField (h : IsIndSchemeOnAlgebras F) {K L : CommAlgCat.{u} k} (hK : IsField K)
    [Nontrivial L] [Subsingleton (PrimeSpectrum L)] (f : K ⟶ L) :
    Function.Injective (F.map f) := by
  obtain ⟨J, _, _, Z, ι, hP⟩ := h
  intro x y hxy
  obtain ⟨i, ⟨s⟩, rfl⟩ := hP.exists_preimage K x
  obtain ⟨j, ⟨t⟩, rfl⟩ := hP.exists_preimage K y
  have hs := app_comp (ι i) f s
  have ht := app_comp (ι j) f t
  have key := eq_of_app_eq hP (IsFiltered.leftToMax i j) (IsFiltered.rightToMax i j) _ _
    (hs.trans (hxy.trans ht.symm))
  have hflat : Flat (Spec.map (CommRingCat.ofHom f.hom.toRingHom)) := by
    let := hK.toField
    let := f.hom.toRingHom.toAlgebra
    rw [HasRingHomProperty.Spec_iff (P := @Flat)]
    exact RingHom.flat_algebraMap_iff.2 inferInstance
  have : Flat ((algSpec k).map f.op).left := hflat
  have : Surjective ((algSpec k).map f.op).left := by
    refine ⟨fun p => ?_⟩
    have : Subsingleton (PrimeSpectrum K) := by
      let := hK.toField
      infer_instance
    exact ⟨Classical.arbitrary (PrimeSpectrum L), Subsingleton.elim (α := PrimeSpectrum K) _ _⟩
  have : Epi ((algSpec k).map f.op).left := Flat.epi_of_flat_of_surjective _
  have hst : s ≫ Z.map (IsFiltered.leftToMax i j) = t ≫ Z.map (IsFiltered.rightToMax i j) :=
    Over.OverMorphism.ext ((cancel_epi ((algSpec k).map f.op).left).1
      (congrArg CommaMorphism.left
        (((Category.assoc _ _ _).symm.trans key).trans (Category.assoc _ _ _))))
  have ha := app_map hP (IsFiltered.leftToMax i j) s
  have hb := app_map hP (IsFiltered.rightToMax i j) t
  exact ha.symm.trans
    ((congrArg (fun r => (ι (IsFiltered.max i j)).app K (point r)) hst).trans hb)

/-- An ind-scheme has at most one point with values in the zero algebra. -/
theorem subsingleton_of_subsingleton (h : IsIndSchemeOnAlgebras F) (R : CommAlgCat.{u} k)
    [Subsingleton R] : Subsingleton (F.obj R) := by
  obtain ⟨J, _, _, Z, ι, hP⟩ := h
  refine ⟨fun x y => ?_⟩
  obtain ⟨i, ⟨s⟩, rfl⟩ := hP.exists_preimage R x
  obtain ⟨j, ⟨t⟩, rfl⟩ := hP.exists_preimage R y
  have ha := app_map hP (IsFiltered.leftToMax i j) s
  have hb := app_map hP (IsFiltered.rightToMax i j) t
  have : IsEmpty ↥(unop ((algSpec k).rightOp.obj R)).left :=
    inferInstanceAs (IsEmpty (PrimeSpectrum R))
  have hst : s ≫ Z.map (IsFiltered.leftToMax i j) = t ≫ Z.map (IsFiltered.rightToMax i j) :=
    Over.OverMorphism.ext (isInitialOfIsEmpty.hom_ext _ _)
  exact ha.symm.trans
    ((congrArg (fun r => (ι (IsFiltered.max i j)).app R (point r)) hst).trans hb)

/-- A point of an ind-projective functor over the fraction field of a valuation ring extends to
the ring once its image does. -/
theorem exists_extension {Y : Over (Spec k)}
    {p : F ⟶ (Scheme.schemePoints k).obj Y ⋙ uliftFunctor.{w}} (h : IsIndProjectiveOnAlgebras p)
    (O K : Type u) [CommRing O] [IsDomain O] [ValuationRing O] [Field K] [Algebra k O]
    [Algebra O K] [Algebra k K] [IsScalarTower k O K] [IsFractionRing O K]
    (x : F.obj (CommAlgCat.of k K)) (y : (algSpec k).obj (op (CommAlgCat.of k O)) ⟶ Y)
    (hxy : p.app _ x =
      ULift.up ((algSpec k).map (CommAlgCat.ofHom (IsScalarTower.toAlgHom k O K)).op ≫ y)) :
    ∃ x', F.map (CommAlgCat.ofHom (IsScalarTower.toAlgHom k O K)) x' = x := by
  obtain ⟨J, _, _, Z, ι, hP, hproj⟩ := h
  obtain ⟨j, ⟨z⟩, rfl⟩ := hP.exists_preimage _ x
  obtain ⟨q, hq, hqp⟩ := hproj j
  have hz : z ≫ q =
      (algSpec k).map (CommAlgCat.ofHom (IsScalarTower.toAlgHom k O K)).op ≫ y :=
    congrArg ULift.down ((ConcreteCategory.congr_hom (C := Type (max u w))
      (NatTrans.congr_app hqp (CommAlgCat.of k K)) (point z)).trans hxy)
  have := isProper_of_isProjectiveOver hq
  have hval : ValuativeCriterion.Existence q.left := by
    have h := this
    rw [IsProper.eq_valuativeCriterion] at h
    exact (ValuativeCriterion.iff.1 h.1.1.1).1
  let S : ValuativeCommSq q.left :=
    { R := O, K := K, i₁ := z.left, i₂ := y.left, commSq := ⟨congrArg CommaMorphism.left hz⟩ }
  obtain ⟨⟨l, hl₁, hl₂⟩⟩ := hval S
  let z' : (algSpec k).obj (op (CommAlgCat.of k O)) ⟶ Z.obj j :=
    Over.homMk l (by
      rw [← Over.w q]
      exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ Y.hom) hl₂).trans (Over.w y)))
  refine ⟨(ι j).app _ (point z'), (app_comp (ι j) _ z').symm.trans ?_⟩
  exact congrArg (fun r => (ι j).app _ (point r)) (Over.OverMorphism.ext hl₁)

/-- **Ind-projective functors are stable under base change** along a map of schemes.  So the fibres
over the points of `Y` with values in `k` are ind-projective over `k`. -/
theorem isIndProjective_of_isPullback {Y Y' : Over (Spec k)}
    {F F' : CommAlgCat.{u} k ⥤ Type (max u w)}
    {p : F ⟶ (Scheme.schemePoints k).obj Y ⋙ uliftFunctor.{w}}
    {p' : F' ⟶ (Scheme.schemePoints k).obj Y' ⋙ uliftFunctor.{w}} {f : F' ⟶ F} {g : Y' ⟶ Y}
    (h : IsPullback f p' p
      (Functor.whiskerRight ((Scheme.schemePoints k).map g) uliftFunctor.{w}))
    (hp : IsIndProjectiveOnAlgebras p) : IsIndProjectiveOnAlgebras p' := by
  obtain ⟨J, _, _, Z, ι, hP, hq⟩ := hp
  choose q hq hqp using hq
  have hqp' (j : J) (R : CommAlgCat.{u} k) (s : (algSpec k).obj (op R) ⟶ Z.obj j) :
      p.app R ((ι j).app R (point s)) = ULift.up (s ≫ q j) :=
    (ConcreteCategory.congr_hom (C := Type (max u w)) (NatTrans.congr_app (hqp j) R)
      (point s)).symm
  have hZq {i j : J} (a : i ⟶ j) : Z.map a ≫ q j = q i := by
    refine Scheme.schemePoints_hom_ext fun R s => ?_
    rw [← Category.assoc]
    refine congrArg ULift.down ((hqp' j R (s ≫ Z.map a)).symm.trans ?_)
    exact (congrArg (p.app R) (app_map hP a s)).trans (hqp' i R s)
  let D : J ⥤ Over Y :=
    { obj := fun j => Over.mk (q j)
      map := fun a => Over.homMk (Z.map a) (hZq a)
      map_id := fun j => Over.OverMorphism.ext (Z.map_id j)
      map_comp := fun a b => Over.OverMorphism.ext (Z.map_comp a b) }
  let Z' : J ⥤ Over (Spec k) := D ⋙ Over.pullback g ⋙ Over.forget Y'
  let f' (j : J) : Z'.obj j ⟶ Z.obj j := pullback.fst (q j) g
  let q' (j : J) : Z'.obj j ⟶ Y' := pullback.snd (q j) g
  have hsq (j : J) : IsPullback (f' j) (q' j) (q j) g := IsPullback.of_hasPullback _ _
  have hf' {i j : J} (a : i ⟶ j) : Z'.map a ≫ f' j = f' i ≫ Z.map a := pullback.lift_fst _ _ _
  have hq' {i j : J} (a : i ⟶ j) : Z'.map a ≫ q' j = q' i := pullback.lift_snd _ _ _
  have hpt (R : CommAlgCat.{u} k) := (Types.isPullback_iff _ _ _ _).1
    (h.map ((evaluation (CommAlgCat.{u} k) (Type (max u w))).obj R))
  let τ {A B : Over (Spec k)} (m : A ⟶ B) := Functor.whiskerRight ((Scheme.schemePoints k).map m)
    uliftFunctor.{w}
  have hw (j : J) : (τ (f' j) ≫ ι j) ≫ p = τ (q' j) ≫ τ g := by
    rw [Category.assoc, ← hqp j, ← Functor.whiskerRight_comp, ← Functor.whiskerRight_comp,
      ← Functor.map_comp, ← Functor.map_comp, (hsq j).w]
  let ι' (j : J) : (Scheme.schemePoints k).obj (Z'.obj j) ⋙ uliftFunctor.{w} ⟶ F' :=
    h.lift (τ (f' j) ≫ ι j) (τ (q' j)) (hw j)
  have hι'f (j : J) (R : CommAlgCat.{u} k) (s : (algSpec k).obj (op R) ⟶ Z'.obj j) :
      f.app R ((ι' j).app R (point s)) = (ι j).app R (point (s ≫ f' j)) :=
    ConcreteCategory.congr_hom (C := Type (max u w))
      (NatTrans.congr_app (h.lift_fst _ _ (hw j)) R) (point s)
  have hι'p (j : J) (R : CommAlgCat.{u} k) (s : (algSpec k).obj (op R) ⟶ Z'.obj j) :
      p'.app R ((ι' j).app R (point s)) = point (s ≫ q' j) :=
    ConcreteCategory.congr_hom (C := Type (max u w))
      (NatTrans.congr_app (h.lift_snd _ _ (hw j)) R) (point s)
  refine ⟨J, _, inferInstance, Z', ι', ⟨fun i j a => ?_, fun i j a => ?_, fun j R => ?_,
    fun R x => ?_⟩, fun j => ⟨q' j, isProjectiveOver_of_isPullback (hsq j) (hq j), ?_⟩⟩
  · have hi : IsPullback (Z'.map a ≫ q' j) (f' i) g (Z.map a ≫ q j) := by
      rw [hq', hZq]
      exact (hsq i).flip
    have hsq' := (IsPullback.of_right hi (hf' a) (hsq j).flip).map (Over.forget _)
    exact MorphismProperty.of_isPullback hsq'.flip (hP.isClosedImmersion a)
  · refine h.hom_ext ?_ ?_
    · rw [Category.assoc, h.lift_fst _ _ (hw j), h.lift_fst _ _ (hw i), ← hP.naturality a]
      simp only [τ, ← Category.assoc, ← Functor.whiskerRight_comp, ← Functor.map_comp, hf' a]
    · rw [Category.assoc, h.lift_snd _ _ (hw j), h.lift_snd _ _ (hw i)]
      simp only [τ, ← Functor.whiskerRight_comp, ← Functor.map_comp, hq' a]
  · rintro ⟨s⟩ ⟨t⟩ e
    refine congrArg ULift.up ((hsq j).hom_ext ?_ ?_)
    · exact congrArg ULift.down (hP.injective j R
        ((hι'f j R s).symm.trans ((congrArg (f.app R) e).trans (hι'f j R t))))
    · exact congrArg ULift.down
        ((hι'p j R s).symm.trans ((congrArg (p'.app R) e).trans (hι'p j R t)))
  · obtain ⟨j, ⟨s⟩, hs⟩ := hP.exists_preimage R (f.app R x)
    have hx : s ≫ q j = (p'.app R x).down ≫ g := congrArg ULift.down
      ((hqp' j R s).symm.trans ((congrArg (p.app R) hs).trans
        (ConcreteCategory.congr_hom (C := Type (max u w)) (hpt R).1 x)))
    refine ⟨j, point ((hsq j).lift s (p'.app R x).down hx), (hpt R).2.1 _ _ ⟨?_, ?_⟩⟩
    · exact (hι'f j R _).trans
        ((congrArg (fun r => (ι j).app R (point r)) ((hsq j).lift_fst _ _ hx)).trans hs)
    · exact (hι'p j R _).trans (congrArg ULift.up ((hsq j).lift_snd _ _ hx))
  · exact (h.lift_snd _ _ (hw j)).symm

end General

section FiniteField

/-- A scheme of finite type over the field with two elements has finitely many rational points. -/
theorem finite_rationalPoints {X : Scheme.{0}} (s : X ⟶ Spec (CommRingCat.of (ZMod 2)))
    [LocallyOfFiniteType s] [CompactSpace X] : Finite (Spec (CommRingCat.of (ZMod 2)) ⟶ X) := by
  let 𝒰 := X.affineCover.finiteSubcover
  have h (i : 𝒰.I₀) : Finite (Spec (CommRingCat.of (ZMod 2)) ⟶ 𝒰.X i) := by
    let φ : CommRingCat.of (ZMod 2) ⟶ Γ(𝒰.X i, ⊤) :=
      Spec.preimage ((𝒰.X i).isoSpec.inv ≫ 𝒰.f i ≫ s)
    have hφ : φ.hom.FiniteType := by
      rw [← HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType), Spec.map_preimage]
      infer_instance
    let _ : Algebra (ZMod 2) Γ(𝒰.X i, ⊤) := φ.hom.toAlgebra
    obtain ⟨S, hS⟩ : Algebra.FiniteType (ZMod 2) Γ(𝒰.X i, ⊤) := hφ
    let ψ (t : Spec (CommRingCat.of (ZMod 2)) ⟶ 𝒰.X i) : Γ(𝒰.X i, ⊤) →ₐ[ZMod 2] ZMod 2 :=
      { (Spec.preimage (t ≫ (𝒰.X i).isoSpec.hom)).hom with
        commutes' := fun r => congrArg (fun g : ZMod 2 →+* ZMod 2 => g r)
          (Subsingleton.elim ((Spec.preimage (t ≫ (𝒰.X i).isoSpec.hom)).hom.comp φ.hom) _) }
    refine Finite.of_injective (β := S → ZMod 2) (fun t x => ψ t x) fun t t' h => ?_
    have h1 : ψ t = ψ t' := AlgHom.ext_of_adjoin_eq_top hS fun x hx => congrFun h ⟨x, hx⟩
    rw [← cancel_mono (𝒰.X i).isoSpec.hom, ← Spec.map_preimage (t ≫ _),
      ← Spec.map_preimage (t' ≫ _)]
    exact congrArg Spec.map (CommRingCat.hom_ext (congrArg AlgHom.toRingHom h1))
  refine Finite.of_surjective (fun t : Σ i, (Spec (CommRingCat.of (ZMod 2)) ⟶ 𝒰.X i) =>
    t.2 ≫ 𝒰.f t.1) fun t => ?_
  obtain ⟨i, y, hy⟩ := 𝒰.exists_eq (t (Classical.arbitrary (PrimeSpectrum (ZMod 2))))
  refine ⟨⟨i, IsOpenImmersion.lift (𝒰.f i) t ?_⟩, IsOpenImmersion.lift_fac _ _ _⟩
  rintro _ ⟨x, rfl⟩
  exact ⟨y, hy.trans (congrArg t (Subsingleton.elim (α := PrimeSpectrum (ZMod 2)) _ _))⟩

set_option backward.isDefEq.respectTransparency.types false in
/-- A finite map need not be projective: let `n` points lie over the `n`-th of countably many
points over the field with two elements.  No projective space has room for all these fibres. -/
theorem exists_isFinite_not_isProjectiveOver :
    ∃ (Z Y : Over (Spec (CommRingCat.of (ZMod 2)))) (q : Z ⟶ Y),
      IsFinite q.left ∧ ¬ IsProjectiveOver q := by
  let pt := Spec (CommRingCat.of (ZMod 2))
  let A (n : ℕ) := Spec (CommRingCat.of (Fin n → ZMod 2))
  let f (n : ℕ) : A n ⟶ pt :=
    Spec.map (CommRingCat.ofHom (algebraMap (ZMod 2) (Fin n → ZMod 2)))
  let Y : Over pt := Over.mk (Sigma.desc fun _ : ℕ => 𝟙 pt)
  let g : (∐ A) ⟶ Y.left := Limits.Sigma.map f
  have hg (n : ℕ) : Sigma.ι A n ≫ g = f n ≫ Sigma.ι (fun _ : ℕ => pt) n := Limits.ι_colimMap _ _
  have hgx (n : ℕ) (x : A n) : g (Sigma.ι A n x) = Sigma.ι (fun _ : ℕ => pt) n (f n x) := by
    rw [← Scheme.Hom.comp_apply, hg, Scheme.Hom.comp_apply]
  refine ⟨Over.mk (g ≫ Y.hom), Y, Over.homMk g, ?_, ?_⟩
  · have hp (n : ℕ) : IsPullback (Sigma.ι A n) (f n) g (Sigma.ι (fun _ : ℕ => pt) n) := by
      refine (IsOpenImmersion.isPullback _ _ _ _ (hg n) (le_antisymm ?_ ?_)).flip
      · rintro x ⟨y, hxy⟩
        obtain ⟨⟨l, x⟩, rfl⟩ := (sigmaMk A).surjective x
        rw [sigmaMk_mk, hgx] at hxy
        obtain rfl : n = l := congrArg Sigma.fst ((sigmaι_eq_iff _ _ _ _ _).1 hxy)
        exact ⟨x, (sigmaMk_mk _ _ _).symm⟩
      · rintro _ ⟨x, rfl⟩
        exact ⟨f n x, (hgx n x).symm⟩
    refine (IsZariskiLocalAtTarget.iff_of_openCover (P := @IsFinite)
      (sigmaOpenCover fun _ : ℕ => pt)).2 fun n => ?_
    have hf : IsFinite (f n) := by
      rw [IsFinite.SpecMap_iff]
      exact RingHom.finite_algebraMap.2 inferInstance
    have h : pullback.snd g (Sigma.ι (fun _ : ℕ => pt) n) = (hp n).isoPullback.inv ≫ f n :=
      (hp n).isoPullback_inv_snd.symm
    change IsFinite (pullback.snd g (Sigma.ι (fun _ : ℕ => pt) n))
    rw [h]
    infer_instance
  · rintro ⟨m, i, hi, h⟩
    have : CompactSpace (projectiveSpaceRing m (ZMod 2)) :=
      QuasiCompact.compactSpace_of_compactSpace (projectiveSpaceToBase m (ZMod 2))
    have : Finite (pt ⟶ projectiveSpaceRing m (ZMod 2)) :=
      finite_rationalPoints (projectiveSpaceToBase m (ZMod 2))
    let n := Nat.card (pt ⟶ projectiveSpaceRing m (ZMod 2)) + 1
    let e (a : Fin n) : pt ⟶ A n := Spec.map (CommRingCat.ofHom (Pi.evalRingHom _ a))
    have he (a : Fin n) : e a ≫ f n = 𝟙 pt := by
      refine (Spec.map_comp _ _).symm.trans (Eq.trans ?_ (Spec.map_id _))
      exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun _ => rfl))
    have hinj : Function.Injective fun a => e a ≫ Sigma.ι A n ≫ i ≫ pullback.snd _ _ := by
      intro a b hab
      have h1 (a : Fin n) : ((e a ≫ Sigma.ι A n) ≫ i) ≫ pullback.fst _ _ =
          Sigma.ι (fun _ : ℕ => pt) n := by
        rw [Category.assoc, h, Category.assoc]
        exact (congrArg (e a ≫ ·) (hg n)).trans ((Category.assoc _ _ _).symm.trans
          ((congrArg (· ≫ _) (he a)).trans (Category.id_comp _)))
      have h2 : (e a ≫ Sigma.ι A n) ≫ i = (e b ≫ Sigma.ι A n) ≫ i :=
        pullback.hom_ext ((h1 a).trans (h1 b).symm) (by simpa only [Category.assoc] using hab)
      have h3 : e a = e b := by rwa [cancel_mono, cancel_mono] at h2
      have h4 : (Pi.single a 1 : Fin n → ZMod 2) a = (Pi.single a 1 : Fin n → ZMod 2) b :=
        congrArg (fun r => r.hom (Pi.single a 1)) (Spec.map_injective h3)
      by_contra hne
      simp [Ne.symm hne] at h4
    have := Nat.card_le_card_of_injective _ hinj
    simp [n] at this

end FiniteField

section Rational

/-- The ground field. -/
abbrev ground : CommRingCat := CommRingCat.of ℚ

/-- The affine line over `ℚ`. -/
abbrev line : Over (Spec ground) :=
  (algSpec ground).obj (op (CommAlgCat.of ℚ (Polynomial ℚ)))

/-- The point of the line with coordinate `r`. -/
def linePoint {R : Type} [CommRing R] [Algebra ℚ R] (r : R) :
    (algSpec ground).obj (op (CommAlgCat.of ℚ R)) ⟶ line :=
  (algSpec ground).map (CommAlgCat.ofHom (Polynomial.aeval (R := ℚ) r)).op

/-- The affine line is not projective. -/
theorem not_isProjectiveOver_line :
    ¬ IsProjectiveOver (Over.homMk line.hom : line ⟶ Over.mk (𝟙 (Spec ground))) := fun h => by
  have h1 : IsProper line.hom := isProper_of_isProjectiveOver h
  have h2 : IsFinite (Spec.map (CommRingCat.ofHom (algebraMap ℚ (Polynomial ℚ)))) :=
    IsFinite.iff_isProper_and_isAffineHom.2 ⟨h1, inferInstance⟩
  rw [IsFinite.SpecMap_iff] at h2
  exact Polynomial.not_finite (RingHom.finite_algebraMap.1 h2)

/-- The zero map of the line to itself. -/
def zeroMap : line ⟶ line :=
  (algSpec ground).map (CommAlgCat.ofHom (Polynomial.aeval (R := ℚ) (0 : Polynomial ℚ))).op

/-- The coordinate of the power series, as a fraction. -/
abbrev uniformiser : FractionRing (PowerSeries ℚ) :=
  algebraMap (PowerSeries ℚ) _ PowerSeries.X

/-- The point of the line with coordinate `t⁻¹` does not extend over the power series in `t`. -/
theorem comp_ne_linePoint_inv
    (x : (algSpec ground).obj (op (CommAlgCat.of ℚ (PowerSeries ℚ))) ⟶ line) :
    (algSpec ground).map (CommAlgCat.ofHom (IsScalarTower.toAlgHom ℚ (PowerSeries ℚ)
      (FractionRing (PowerSeries ℚ)))).op ≫ x ≠ linePoint uniformiser⁻¹ := fun hx => by
  obtain ⟨φ, rfl⟩ := algSpec.fullyFaithful.map_surjective x
  have h1 := congrArg (fun r => r.unop.hom Polynomial.X)
    (algSpec.fullyFaithful.map_injective (((algSpec ground).map_comp _ _).trans hx))
  simp only [unop_comp, Quiver.Hom.unop_op, CommAlgCat.hom_comp, AlgHom.comp_apply,
    CommAlgCat.hom_ofHom, Polynomial.aeval_X, IsScalarTower.toAlgHom_apply] at h1
  have ht : uniformiser ≠ 0 := fun e => PowerSeries.X_ne_zero
    ((IsFractionRing.injective (PowerSeries ℚ) (FractionRing (PowerSeries ℚ)))
      (e.trans (map_zero _).symm))
  have h2 : φ.unop.hom Polynomial.X * PowerSeries.X = 1 :=
    IsFractionRing.injective (PowerSeries ℚ) (FractionRing (PowerSeries ℚ)) (by
      rw [map_mul, h1, map_one]; exact inv_mul_cancel₀ ht)
  simpa using congrArg (PowerSeries.constantCoeff (R := ℚ)) h2

/-- The affine line is an ind-scheme that is not ind-projective over the point. -/
theorem not_isIndProjective_line : ¬ IsIndProjectiveOnAlgebras.{0, 0} (Functor.whiskerRight
    ((Scheme.schemePoints ground).map (Over.mkIdTerminal.from line)) uliftFunctor.{0}) := fun h => by
  obtain ⟨⟨x⟩, hx⟩ := exists_extension h (PowerSeries ℚ) (FractionRing (PowerSeries ℚ))
    (ULift.up (linePoint uniformiser⁻¹)) (Over.mkIdTerminal.from _)
    (congrArg ULift.up (Over.mkIdTerminal.hom_ext _ _))
  exact comp_ne_linePoint_inv x (congrArg ULift.down hx)

/-- The line is not ind-projective over itself by the zero map, although it is by the identity. -/
theorem not_isIndProjective_zeroMap :
    ¬ IsIndProjectiveOnAlgebras.{0, 0} (Functor.whiskerRight ((Scheme.schemePoints ground).map zeroMap)
      uliftFunctor.{0}) := fun h => by
  have hzero : linePoint uniformiser⁻¹ ≫ zeroMap = linePoint 0 := by
    refine ((algSpec ground).map_comp _ _).symm.trans (congrArg (algSpec ground).map ?_)
    refine Quiver.Hom.unop_inj (CommAlgCat.hom_ext ?_)
    refine Polynomial.algHom_ext ?_
    simp
  have hres : (algSpec ground).map (CommAlgCat.ofHom (IsScalarTower.toAlgHom ℚ (PowerSeries ℚ)
      (FractionRing (PowerSeries ℚ)))).op ≫ linePoint (0 : PowerSeries ℚ) = linePoint 0 := by
    refine ((algSpec ground).map_comp _ _).symm.trans (congrArg (algSpec ground).map ?_)
    refine Quiver.Hom.unop_inj (CommAlgCat.hom_ext ?_)
    refine Polynomial.algHom_ext ?_
    simp
  obtain ⟨⟨x⟩, hx⟩ := exists_extension h (PowerSeries ℚ) (FractionRing (PowerSeries ℚ))
    (ULift.up (linePoint uniformiser⁻¹)) (linePoint 0) (congrArg ULift.up (hzero.trans hres.symm))
  exact comp_ne_linePoint_inv x (congrArg ULift.down hx)

/-- The identity of the line is ind-projective. -/
theorem isIndProjective_id_line : IsIndProjectiveOnAlgebras.{0, 0}
    (Functor.whiskerRight ((Scheme.schemePoints ground).map (𝟙 line)) uliftFunctor.{0}) := by
  have : IsClosedImmersion (𝟙 line : line ⟶ line).left :=
    inferInstanceAs (IsClosedImmersion (𝟙 line.left))
  exact isIndProjective_points _ (isProjectiveOver_of_isClosedImmersion _)

/-- A constant functor with two values is no ind-scheme. -/
theorem not_isIndScheme_const :
    ¬ IsIndSchemeOnAlgebras.{0, 0} ((Functor.const (CommAlgCat.{0} ground)).obj Bool) := fun h => by
  let _ : Algebra ℚ PUnit := PUnit.algebra
  have := subsingleton_of_subsingleton h (CommAlgCat.of ℚ PUnit)
  exact Bool.false_ne_true (this.elim false true)

/-- Square classes of units, as a functor on algebras. -/
def squareClasses : CommAlgCat.{0} ground ⥤ Type where
  obj R := Rˣ ⧸ (powMonoidHom 2 : Rˣ →* Rˣ).range
  map f := ↾QuotientGroup.map _ _ (Units.map (f.hom : _ →* _)) (by
    rintro _ ⟨v, rfl⟩
    exact ⟨Units.map (f.hom : _ →* _) v, (map_pow _ v 2).symm⟩)
  map_id R := by
    ext x
    obtain ⟨v, rfl⟩ := QuotientGroup.mk_surjective x
    rfl
  map_comp f g := by
    ext x
    obtain ⟨v, rfl⟩ := QuotientGroup.mk_surjective x
    rfl

/-- Square classes are no ind-scheme: `-1` becomes a square in `ℂ`. -/
theorem not_isIndScheme_squareClasses : ¬ IsIndSchemeOnAlgebras.{0, 0} squareClasses := fun h => by
  have := map_injective_of_isField (K := CommAlgCat.of ℚ ℚ) (L := CommAlgCat.of ℚ ℂ) h
    (Field.toIsField ℚ) (CommAlgCat.ofHom (Algebra.ofId ℚ ℂ))
  have h1 : (QuotientGroup.mk (-1 : ℚˣ) : squareClasses.obj (CommAlgCat.of ℚ ℚ)) =
      QuotientGroup.mk (1 : ℚˣ) := this (by
    refine QuotientGroup.eq.2 ?_
    refine ⟨Units.mk0 Complex.I Complex.I_ne_zero, Units.ext ?_⟩
    simp [sq])
  obtain ⟨v, hv⟩ := QuotientGroup.eq.1 h1
  have h2 := congrArg Units.val hv
  simp only [powMonoidHom_apply, Units.val_pow_eq_pow_val, mul_one, Units.val_neg, Units.val_one,
    inv_neg, inv_one] at h2
  nlinarith [sq_nonneg (v : ℚ)]

end Rational

section FormalDisc

open Polynomial

variable (k : CommRingCat.{u})

/-- The algebra `k[X]/(X^(n+1))`. -/
abbrev truncated (n : ℕ) : Type u :=
  k[X] ⧸ Ideal.span {(X : k[X]) ^ (n + 1)}

/-- The ideals of the truncations decrease. -/
theorem span_le {n m : ℕ} (h : n ≤ m) :
    Ideal.span {(X : k[X]) ^ (m + 1)} ≤ Ideal.span {X ^ (n + 1)} :=
  Ideal.span_singleton_le_span_singleton.2 (pow_dvd_pow X (Nat.add_le_add_right h 1))

/-- The projection between two truncations. -/
def truncate {n m : ℕ} (h : n ≤ m) : truncated k m →ₐ[k] truncated k n :=
  Ideal.Quotient.factorₐ k (span_le k h)

theorem truncate_refl (n : ℕ) : truncate k (le_refl n) = AlgHom.id k _ :=
  Ideal.Quotient.algHom_ext _ (Polynomial.algHom_ext (by simp [truncate]))

theorem truncate_comp {n m l : ℕ} (h : n ≤ m) (h' : m ≤ l) :
    (truncate k h).comp (truncate k h') = truncate k (h.trans h') :=
  Ideal.Quotient.algHom_ext _ (Polynomial.algHom_ext (by simp [truncate]))

/-- The quotients `k[X]/(X^(n+1))` with their projections. -/
def truncation : ULift.{u} ℕ ⥤ (CommAlgCat.{u} k)ᵒᵖ where
  obj n := op (CommAlgCat.of k (truncated k n.down))
  map h := (CommAlgCat.ofHom (truncate k h.le)).op
  map_id n := Quiver.Hom.unop_inj (CommAlgCat.hom_ext (truncate_refl k n.down))
  map_comp a b := Quiver.Hom.unop_inj (CommAlgCat.hom_ext (truncate_comp k a.le b.le).symm)

/-- The thickenings of the origin of the line. -/
abbrev thickening : ULift.{u} ℕ ⥤ Over (Spec k) :=
  truncation k ⋙ algSpec k

/-- The formal disc: the nilpotent elements of an algebra. -/
def formalDisc : CommAlgCat.{u} k ⥤ Type u where
  obj R := {x : R // IsNilpotent x}
  map f := ↾fun x => ⟨f.hom x.1, x.2.map f.hom⟩

/-- The value at the coordinate of a map from a truncation. -/
def valueAt {n : ℕ} {R : CommAlgCat.{u} k} (φ : truncated k n →ₐ[k] R) : {x : R // IsNilpotent x} :=
  ⟨φ (Ideal.Quotient.mk _ X), n + 1, by
    rw [← map_pow, ← map_pow, Ideal.Quotient.eq_zero_iff_mem.2
      (Ideal.mem_span_singleton_self _), map_zero]⟩

/-- The algebra map of a point of a thickening. -/
def pointHom {n : ULift.{u} ℕ} {R : CommAlgCat.{u} k}
    (a : (algSpec k).obj (op R) ⟶ (thickening k).obj n) : truncated k n.down →ₐ[k] R :=
  ((algSpec.fullyFaithful (R := k)).preimage a).unop.hom

theorem pointHom_map {n : ULift.{u} ℕ} {R : CommAlgCat.{u} k}
    (φ : op R ⟶ (truncation k).obj n) : pointHom k ((algSpec k).map φ) = φ.unop.hom := by
  unfold pointHom
  erw [algSpec.fullyFaithful.preimage_map]

theorem pointHom_comp {n : ULift.{u} ℕ} {R S : CommAlgCat.{u} k}
    (a : (algSpec k).obj (op R) ⟶ (thickening k).obj n) (f : R ⟶ S) :
    pointHom k ((algSpec k).map f.op ≫ a) = f.hom.comp (pointHom k a) := by
  obtain ⟨φ, rfl⟩ := algSpec.fullyFaithful.map_surjective a
  rw [← Functor.map_comp, pointHom_map, pointHom_map]
  rfl

/-- The value of a point of a thickening at the coordinate. -/
def coordinate (n : ULift.{u} ℕ) :
    (Scheme.schemePoints k).obj ((thickening k).obj n) ⋙ uliftFunctor.{u} ⟶ formalDisc k where
  app R := ↾fun a => valueAt k (pointHom k (n := n) (R := R) (ULift.down a))
  naturality R S f := by
    ext a
    exact Subtype.ext (DFunLike.congr_fun (pointHom_comp k (ULift.down a) f) _)

/-- The thickenings present the formal disc. -/
theorem isIndPresentation_formalDisc :
    IsIndPresentation.{u, u} (thickening k) (coordinate k) := by
  refine ⟨fun n m h => ?_, fun n m h => ?_, fun n R a b h => ?_, fun R x => ?_⟩
  · exact IsClosedImmersion.spec_of_surjective _
      (Ideal.Quotient.factor_surjective (span_le k h.le))
  · ext R a
    obtain ⟨a⟩ := a
    obtain ⟨φ, rfl⟩ := algSpec.fullyFaithful.map_surjective a
    refine Subtype.ext ?_
    show pointHom k (n := m) ((algSpec k).map φ ≫ (algSpec k).map ((truncation k).map h)) _ =
      pointHom k (n := n) ((algSpec k).map φ) _
    rw [← Functor.map_comp, pointHom_map, pointHom_map]
    exact congrArg φ.unop.hom (Ideal.Quotient.factor_mk (span_le k h.le) X)
  · obtain ⟨a⟩ := a
    obtain ⟨b⟩ := b
    obtain ⟨φ, rfl⟩ := algSpec.fullyFaithful.map_surjective a
    obtain ⟨ψ, rfl⟩ := algSpec.fullyFaithful.map_surjective b
    have h1 : pointHom k (n := n) ((algSpec k).map φ) (Ideal.Quotient.mk _ X) =
        pointHom k (n := n) ((algSpec k).map ψ) (Ideal.Quotient.mk _ X) := congrArg Subtype.val h
    rw [pointHom_map, pointHom_map] at h1
    exact congrArg (fun r => ULift.up ((algSpec k).map r)) (Quiver.Hom.unop_inj
      (CommAlgCat.hom_ext (Ideal.Quotient.algHom_ext _ (Polynomial.algHom_ext h1))))
  · obtain ⟨x, n, hn⟩ := x
    let φ : truncated k n →ₐ[k] R := Ideal.Quotient.liftₐ _ (aeval x) fun p hp => by
      obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.1 hp
      simp [pow_succ, hn]
    refine ⟨⟨n⟩, ULift.up ((algSpec k).map (CommAlgCat.ofHom φ).op), Subtype.ext ?_⟩
    show pointHom k (n := ⟨n⟩) ((algSpec k).map (CommAlgCat.ofHom φ).op) _ = x
    refine (DFunLike.congr_fun (pointHom_map k (n := ⟨n⟩) (CommAlgCat.ofHom φ).op) _).trans ?_
    exact (Ideal.Quotient.liftₐ_apply _ _ _ _).trans (aeval_X x)

/-- The formal disc is a union of schemes along closed immersions. -/
theorem isIndScheme_formalDisc : IsIndSchemeOnAlgebras.{u, u} (formalDisc k) :=
  ⟨_, _, inferInstance, _, _, isIndPresentation_formalDisc k⟩

/-- An affine scheme that is proper over the base ring is projective over the point. -/
theorem isProjectiveOver_of_isAffine (Z : Over (Spec k)) [IsAffine Z.left] [IsProper Z.hom] :
    IsProjectiveOver (Over.homMk Z.hom (Category.comp_id _) : Z ⟶ Over.mk (𝟙 (Spec k))) := by
  have hk : IsSeparated (projectiveSpaceToBase 0 k) := inferInstance
  obtain ⟨n, g, hg, hgs⟩ := exists_isImmersion_projectiveSpace (A := k) (Y := Z.left) Z.hom
  have : IsProper (g ≫ projectiveSpaceToBase n k) := by rw [hgs]; infer_instance
  have : IsProper g := IsProper.of_comp g (projectiveSpaceToBase n k)
  have : IsClosedImmersion g := IsClosedImmersion.of_isPreimmersion g g.isClosedMap.isClosed_range
  let i : Z.left ⟶ pullback (Over.mk (𝟙 (Spec k))).hom (projectiveSpaceToBase n k) :=
    pullback.lift Z.hom g ((Category.comp_id _).trans hgs.symm)
  have : IsClosedImmersion (i ≫ pullback.snd _ _) := by
    rw [pullback.lift_snd]; infer_instance
  have : IsSeparated (pullback.snd (Over.mk (𝟙 (Spec k))).hom (projectiveSpaceToBase n k)) :=
    inferInstanceAs (IsSeparated (pullback.snd (𝟙 (Spec k)) (projectiveSpaceToBase n k)))
  exact ⟨n, i, IsClosedImmersion.of_comp i (pullback.snd _ _), pullback.lift_fst _ _ _⟩

/-- The map of the formal disc to the point. -/
def formalDiscToPoint :
    formalDisc k ⟶ (Scheme.schemePoints k).obj (Over.mk (𝟙 (Spec k))) ⋙ uliftFunctor.{u} where
  app R := ↾fun _ => ULift.up (Over.mkIdTerminal.from _)
  naturality _ _ _ := by
    ext x
    exact congrArg ULift.up (Over.mkIdTerminal.hom_ext _ _)

/-- The formal disc is ind-projective over the point. -/
theorem isIndProjective_formalDisc :
    IsIndProjectiveOnAlgebras.{u, u} (formalDiscToPoint k) := by
  refine ⟨_, _, inferInstance, _, _, isIndPresentation_formalDisc k,
    fun n => ⟨Over.homMk ((thickening k).obj n).hom (Category.comp_id _), ?_, ?_⟩⟩
  · have : IsAffine ((thickening k).obj n).left :=
      inferInstanceAs (IsAffine (Spec (CommRingCat.of (truncated k n.down))))
    have : IsFinite ((thickening k).obj n).hom := by
      change IsFinite (Spec.map (CommRingCat.ofHom (algebraMap k (truncated k n.down))))
      rw [IsFinite.SpecMap_iff]
      exact RingHom.finite_algebraMap.2 (Polynomial.Monic.finite_adjoinRoot (monic_X_pow _))
    exact isProjectiveOver_of_isAffine k _
  · ext R x
    exact congrArg ULift.up (Over.mkIdTerminal.hom_ext _ _)

/-- Over the point ind-projective means that in some presentation every member is projective over
the base: a closed subscheme, over `k`, of a projective space. -/
theorem isIndProjective_point_iff {F : CommAlgCat.{u} k ⥤ Type (max u w)}
    (p : F ⟶ (Scheme.schemePoints k).obj (Over.mk (𝟙 (Spec k))) ⋙ uliftFunctor.{w}) :
    IsIndProjectiveOnAlgebras.{u, w} p ↔
      ∃ (J : Type u) (_ : SmallCategory J) (_ : IsFiltered J) (Z : J ⥤ Over (Spec k))
        (ι : ∀ j, (Scheme.schemePoints k).obj (Z.obj j) ⋙ uliftFunctor.{w} ⟶ F),
        IsIndPresentation Z ι ∧ ∀ j, ∃ (n : ℕ) (i : (Z.obj j).left ⟶ projectiveSpaceRing n k),
          IsClosedImmersion i ∧ i ≫ projectiveSpaceToBase n k = (Z.obj j).hom := by
  constructor
  · rintro ⟨J, hC, hJ, Z, ι, hP, hj⟩
    refine ⟨J, hC, hJ, Z, ι, hP, fun j => ?_⟩
    obtain ⟨q, ⟨n, i, hi, hq⟩, -⟩ := hj j
    have : IsIso (pullback.snd (Over.mk (𝟙 (Spec k))).hom (projectiveSpaceToBase n k)) :=
      inferInstanceAs (IsIso (pullback.snd (𝟙 (Spec k)) (projectiveSpaceToBase n k)))
    refine ⟨n, i ≫ pullback.snd _ _, inferInstance, ?_⟩
    rw [Category.assoc, ← pullback.condition, ← Category.assoc, hq]
    exact Over.w q
  · rintro ⟨J, hC, hJ, Z, ι, hP, hj⟩
    refine ⟨J, hC, hJ, Z, ι, hP, fun j => ?_⟩
    obtain ⟨n, i, hi, hb⟩ := hj j
    have : IsIso (pullback.snd (Over.mk (𝟙 (Spec k))).hom (projectiveSpaceToBase n k)) :=
      inferInstanceAs (IsIso (pullback.snd (𝟙 (Spec k)) (projectiveSpaceToBase n k)))
    refine ⟨Over.homMk (Z.obj j).hom (Category.comp_id _), ⟨n,
      i ≫ inv (pullback.snd (Over.mk (𝟙 (Spec k))).hom (projectiveSpaceToBase n k)),
      inferInstance, ?_⟩, ?_⟩
    · have h : inv (pullback.snd (Over.mk (𝟙 (Spec k))).hom (projectiveSpaceToBase n k)) ≫
          pullback.fst _ _ = projectiveSpaceToBase n k := by
        rw [IsIso.inv_comp_eq, ← pullback.condition]
        exact (Category.comp_id _).symm
      rw [Category.assoc, h, hb]
      rfl
    · ext R x
      exact congrArg ULift.up (Over.mkIdTerminal.hom_ext _ _)

/-- The formal disc over `ℚ` is not the functor of points of a scheme: its points over the
truncations do not come from one point over their product. -/
theorem formalDisc_not_representable (Z : Over (Spec (CommRingCat.of ℚ))) :
    IsEmpty ((Scheme.schemePoints (CommRingCat.of ℚ)).obj Z ⋙ uliftFunctor.{0} ≅
      formalDisc (CommRingCat.of ℚ)) := by
  refine ⟨fun e => ?_⟩
  have hinj (R : CommAlgCat.{0} (CommRingCat.of ℚ)) [_root_.IsReduced R] :
      Subsingleton ((algSpec (CommRingCat.of ℚ)).obj (op R) ⟶ Z) :=
    ⟨fun s t => congrArg ULift.down ((e.app R).toEquiv.injective
      (a₁ := point s) (a₂ := point t) (Subtype.ext
        (((e.app R).toEquiv (point s)).2.eq_zero.trans
          ((e.app R).toEquiv (point t)).2.eq_zero.symm)))⟩
  have hspec (W : CommRingCat.{0}) (a b : Spec W ⟶ Spec (CommRingCat.of ℚ)) : a = b := by
    refine (Spec.map_preimage a).symm.trans (Eq.trans ?_ (Spec.map_preimage b))
    exact congrArg Spec.map (CommRingCat.hom_ext (Subsingleton.elim _ _))
  obtain ⟨⟨o⟩, -⟩ := (e.app (CommAlgCat.of (CommRingCat.of ℚ) ℚ)).toEquiv.surjective
    ⟨0, IsNilpotent.zero⟩
  have hone : Subsingleton Z.left := by
    suffices h : ∀ z, ∃ x, o.left x = z by
      refine ⟨fun z z' => ?_⟩
      obtain ⟨x, rfl⟩ := h z
      obtain ⟨x', rfl⟩ := h z'
      exact congrArg o.left (Subsingleton.elim (α := PrimeSpectrum ℚ) x x')
    intro z
    let κ := Z.left.residueField z
    let φ : CommRingCat.of ℚ ⟶ κ := Spec.preimage (Z.left.fromSpecResidueField z ≫ Z.hom)
    let _ : Algebra (CommRingCat.of ℚ) κ := φ.hom.toAlgebra
    let L := CommAlgCat.of (CommRingCat.of ℚ) κ
    have := hinj L
    let a : (algSpec (CommRingCat.of ℚ)).obj (op L) ⟶ Z :=
      Over.homMk (Z.left.fromSpecResidueField z) (hspec _ _ _)
    let b : (algSpec (CommRingCat.of ℚ)).obj (op L) ⟶ Z :=
      (algSpec (CommRingCat.of ℚ)).map (CommAlgCat.ofHom (Algebra.ofId _ L)).op ≫ o
    obtain ⟨c⟩ : Nonempty (PrimeSpectrum κ) := inferInstance
    refine ⟨((algSpec (CommRingCat.of ℚ)).map
      (CommAlgCat.ofHom (Algebra.ofId (CommRingCat.of ℚ) L)).op).left c, ?_⟩
    have hab : b.left c = a.left c := congrArg (fun r => r.left c) (Subsingleton.elim b a)
    exact hab.trans (Scheme.fromSpecResidueField_apply z c)
  have : IsAffine Z.left := by
    obtain ⟨x⟩ : Nonempty Z.left := ⟨o.left (Classical.arbitrary (PrimeSpectrum ℚ))⟩
    obtain ⟨U, hU, hxU, -⟩ :=
      TopologicalSpace.Opens.isBasis_iff_nbhd.1 Z.left.isBasis_affineOpens
        (TopologicalSpace.Opens.mem_top x)
    have hU' : (U : Z.left.Opens) = ⊤ :=
      top_unique fun y _ => Subsingleton.elim x y ▸ hxU
    have : IsAffine (⊤ : Z.left.Opens) := hU' ▸ hU
    exact .of_isIso Z.left.topIso.inv
  let R (n : ℕ) := CommAlgCat.of (CommRingCat.of ℚ) (truncated (CommRingCat.of ℚ) n)
  have hX (n : ℕ) : IsNilpotent (Ideal.Quotient.mk _ X : truncated (CommRingCat.of ℚ) n) :=
    ⟨n + 1, by
      rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.mem_span_singleton_self _⟩
  choose t ht using fun n => (e.app (R n)).toEquiv.surjective ⟨_, hX n⟩
  let tn (n : ℕ) : (algSpec (CommRingCat.of ℚ)).obj (op (R n)) ⟶ Z := ULift.down (t n)
  let P := CommAlgCat.of (CommRingCat.of ℚ) (∀ n, truncated (CommRingCat.of ℚ) n)
  let ψ : Γ(Z.left, ⊤) ⟶ CommRingCat.of (∀ n, truncated (CommRingCat.of ℚ) n) :=
    CommRingCat.ofHom (RingHom.pi fun n =>
      (Spec.preimage ((tn n).left ≫ Z.left.isoSpec.hom)).hom)
  let s : (algSpec (CommRingCat.of ℚ)).obj (op P) ⟶ Z :=
    Over.homMk (Spec.map ψ ≫ Z.left.isoSpec.inv) (hspec _ _ _)
  let π (n : ℕ) : P ⟶ R n := CommAlgCat.ofHom (Pi.evalAlgHom _ _ n)
  have hs (n : ℕ) : (algSpec (CommRingCat.of ℚ)).map (π n).op ≫ s = tn n := by
    refine Over.OverMorphism.ext ?_
    change Spec.map (CommRingCat.ofHom (π n).hom.toRingHom) ≫ Spec.map ψ ≫ Z.left.isoSpec.inv = _
    refine (Spec.map_comp_assoc _ _ _).symm.trans ((Iso.comp_inv_eq _).2 ?_)
    exact (congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun _ => rfl))).trans
      (Spec.map_preimage _)
  obtain ⟨N, hN⟩ := (e.hom.app P (point s)).2
  have h1 : (π N).hom (e.hom.app P (point s)).1 = Ideal.Quotient.mk _ X := by
    refine (congrArg Subtype.val (ConcreteCategory.congr_hom (C := Type)
      (e.hom.naturality (π N)) (point s))).symm.trans ?_
    refine Eq.trans (congrArg (fun r => ((e.hom.app (R N)) (point r)).1) (hs N)) ?_
    exact congrArg Subtype.val (ht N)
  have h2 : (Ideal.Quotient.mk _ X : truncated (CommRingCat.of ℚ) N) ^ N = 0 := by
    rw [← h1, ← map_pow, hN, map_zero]
  rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at h2
  exact absurd ((pow_dvd_pow_iff X_ne_zero not_isUnit_X).1 h2) (by omega)

end FormalDisc

section InfiniteProjectiveSpace

attribute [local instance] MvPolynomial.gradedAlgebra

variable (k : CommRingCat.{u})

/-- The restriction of a coordinate of `ℙᵐ` to `ℙⁿ`: zero after the first `n + 1` coordinates. -/
def restrictedCoordinate {m : ℕ} (n : ℕ) (i : Fin (m + 1)) : MvPolynomial (Fin (n + 1)) k :=
  if hi : i.1 < n + 1 then MvPolynomial.X ⟨i.1, hi⟩ else 0

/-- The restriction of the homogeneous coordinate ring of `ℙᵐ` to `ℙⁿ`. -/
def restrictCoordinates (n m : ℕ) :
    GradedRingHom (MvPolynomial.homogeneousSubmodule (Fin (m + 1)) k)
      (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k) :=
  { (MvPolynomial.aeval (R := k) (restrictedCoordinate k (m := m) n)).toRingHom with
    map_mem := fun {i p} hp => by
      have := MvPolynomial.IsHomogeneous.aeval (n := 1) hp (restrictedCoordinate k (m := m) n)
        (fun i => by
          unfold restrictedCoordinate
          split_ifs
          · exact MvPolynomial.isHomogeneous_X _ _
          · exact MvPolynomial.isHomogeneous_zero _ _ _)
      simpa using this }

theorem restrictCoordinates_apply (n m : ℕ) (p : MvPolynomial (Fin (m + 1)) k) :
    restrictCoordinates k n m p = MvPolynomial.aeval (restrictedCoordinate k n) p :=
  rfl

theorem restrictCoordinates_surjective {n m : ℕ} (h : n ≤ m) :
    Function.Surjective (restrictCoordinates k n m) := by
  intro p
  refine ⟨MvPolynomial.rename (Fin.castLE (Nat.succ_le_succ h)) p, ?_⟩
  rw [restrictCoordinates_apply, MvPolynomial.aeval_rename]
  conv_rhs => rw [← MvPolynomial.aeval_X_left_apply (R := k) p]
  congr 2
  ext1 i
  exact dif_pos i.2

theorem restrictCoordinates_self (n : ℕ) : restrictCoordinates k n n = GradedRingHom.id _ := by
  refine GradedRingHom.ext fun p => ?_
  refine Eq.trans ?_ (MvPolynomial.aeval_X_left_apply (R := k) p)
  refine congrArg (fun f => MvPolynomial.aeval f p) (funext fun i => ?_)
  exact dif_pos i.2

theorem restrictCoordinates_comp {a b : ℕ} (h : a ≤ b) (c : ℕ) :
    (restrictCoordinates k a b).comp (restrictCoordinates k b c) = restrictCoordinates k a c := by
  refine GradedRingHom.ext fun p => ?_
  refine DFunLike.congr_fun (MvPolynomial.algHom_ext (f := (MvPolynomial.aeval
    (restrictedCoordinate k a)).comp (MvPolynomial.aeval (restrictedCoordinate k b)))
    (g := MvPolynomial.aeval (restrictedCoordinate k a)) fun i => ?_) p
  rw [AlgHom.comp_apply, MvPolynomial.aeval_X, MvPolynomial.aeval_X]
  by_cases hi : i.1 < b + 1
  · simp [restrictedCoordinate, hi]
  · have : ¬ i.1 < a + 1 := fun h' => hi (by omega)
    simp [restrictedCoordinate, hi, this]

/-- The inclusion of `ℙⁿ` in `ℙᵐ`, for `n ≤ m`, as the locus where the last coordinates vanish. -/
def includeProjectiveSpace {n m : ℕ} (h : n ≤ m) :
    projectiveSpaceRing n k ⟶ projectiveSpaceRing m k :=
  Proj.map (restrictCoordinates k n m)
    (Proj.irrelevant_le_map_of_surjective _ (restrictCoordinates_surjective k h))

theorem includeProjectiveSpace_toBase {n m : ℕ} (h : n ≤ m) :
    includeProjectiveSpace k h ≫ projectiveSpaceToBase m k = projectiveSpaceToBase n k := by
  unfold includeProjectiveSpace projectiveSpaceToBase
  rw [← Category.assoc, Proj.map_toSpecZero, Category.assoc, ← Spec.map_comp,
    ← CommRingCat.ofHom_comp]
  congr 3
  ext c : 1
  exact Subtype.ext ((MvPolynomial.aeval (restrictedCoordinate k (m := m) n)).commutes c)

/-- The projective spaces of all dimensions, each in the next as a hyperplane. -/
def projectiveSpaces : ULift.{u} ℕ ⥤ Over (Spec k) where
  obj n := Over.mk (projectiveSpaceToBase n.down k)
  map h := Over.homMk (includeProjectiveSpace k h.le) (includeProjectiveSpace_toBase k h.le)
  map_id n := Over.OverMorphism.ext (by
    refine Eq.trans ?_ (Proj.map_id (𝒜 := MvPolynomial.homogeneousSubmodule (Fin (n.down + 1)) k))
    simp only [includeProjectiveSpace, restrictCoordinates_self]
    rfl)
  map_comp {a b c} f g := Over.OverMorphism.ext (by
    refine Eq.trans ?_ (Proj.map_comp (restrictCoordinates k b.down c.down)
      (restrictCoordinates k a.down b.down) _ _)
    simp only [restrictCoordinates_comp k f.le]
    rfl)

/-- Infinite projective space: the union of the projective spaces of all dimensions. -/
abbrev infiniteProjectiveSpace : CommAlgCat.{u} k ⥤ Type u :=
  colimit (pointsSystem.{u, u} (projectiveSpaces k))

/-- The map of infinite projective space to the point. -/
def infiniteProjectiveSpaceToPoint : infiniteProjectiveSpace k ⟶
    (Scheme.schemePoints k).obj (Over.mk (𝟙 (Spec k))) ⋙ uliftFunctor.{u} where
  app R := ↾fun _ => ULift.up (Over.mkIdTerminal.from _)
  naturality _ _ _ := by
    ext x
    exact congrArg ULift.up (Over.mkIdTerminal.hom_ext _ _)

/-- Infinite projective space is ind-projective over the point. -/
theorem isIndProjective_infiniteProjectiveSpace :
    IsIndProjectiveOnAlgebras.{u, u} (infiniteProjectiveSpaceToPoint k) :=
  (isIndProjective_point_iff k _).2 ⟨_, _, inferInstance, _, _,
    (isIndPresentation_iff_isColimit (colimit.cocone (pointsSystem.{u, u} (projectiveSpaces k)))).2
      ⟨fun _ _ h => Proj.isClosedImmersion_map_of_surjective _
        (restrictCoordinates_surjective k h.le), ⟨colimit.isColimit _⟩⟩,
    fun n => ⟨n.down, 𝟙 _, inferInstanceAs (IsClosedImmersion (𝟙 (projectiveSpaceRing n.down k))),
      Category.id_comp _⟩⟩

/-- Infinite projective space over a scheme `Y` is ind-projective over `Y`. -/
theorem isIndProjective_infiniteProjectiveSpace_over (Y : Over (Spec k)) :
    IsIndProjectiveOnAlgebras.{u, u} (pullback.snd (infiniteProjectiveSpaceToPoint k)
      (Functor.whiskerRight ((Scheme.schemePoints k).map (Over.mkIdTerminal.from Y))
        uliftFunctor.{u})) :=
  isIndProjective_of_isPullback (IsPullback.of_hasPullback _ _)
    (isIndProjective_infiniteProjectiveSpace k)

end InfiniteProjectiveSpace

end AlgebraicGeometry.IndSchemeTests

end
