import Canon.AlgebraicTopology.Spectrum.Tested
import Canon.Lemmas.ComplementaryLemmas.FunctionSpectrum.Universal
import Canon.Lemmas.ComplementaryLemmas.LinearSmash.Isometries
import Canon.Lemmas.FoundationalLemmas.SAlgebra.ActionLaws
import Canon.Lemmas.FoundationalLemmas.SphereLSpectrum.Twisted

/-!
# `𝕃`-spectra from actions on points

An action of the linear isometries on the points of a spectrum `X` that is continuous along compact
Hausdorff spaces makes `X` an `𝕃`-spectrum, if `X` is tested by compact Hausdorff spaces.

## Main definitions

* `ComplementaryLemmas.LinearSmash.IsThomFamily`: families of points `y(p)` of the levels `t(p)V`, for a
  family `t` of isometries, that are continuous on Thom spaces.
* `ComplementaryLemmas.LinearSmash.PointAction`: actions of the isometries on the points of a spectrum.
* `ComplementaryLemmas.LinearSmash.PointAction.toLSpectrum`: the `𝕃`-spectrum.

## Main results

* `ComplementaryLemmas.LinearSmash.PointAction.act_toLSpectrum`: its action is the given one.
-/

universe u

open CategoryTheory OnePoint Topology CoordinateFree FoundationalLemmas
open CoordinateFree.IndexingSet (mapIsometry)

noncomputable section

namespace ComplementaryLemmas.LinearSmash

variable {U : Type u} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  {X : Spectrum.{u, u} (IndexingSet.univ : IndexingSet U)} {V W : Level U}

section Family

variable {P : Type u} [TopologicalSpace P] {t : C(P, LinearIsometrySpace U U)}

/-- The function on the Thom space of the complements of the `t(p)V` in `W` that has the values
`y(p)`. -/
def thomValue (hW : ∀ p, (mapIsometry (t p).toLinearIsometry V).1 ≤ W.1)
    (y : ∀ p, X.obj.space (mapIsometry (t p).toLinearIsometry V))
    (q : OnePoint (ThomBundle.Bundle t V W)) : X.obj.space W :=
  q.elim (X.obj.base W) fun b => X.obj.structureMap _ W (hW b.1.1)
    (y b.1.1, OnePoint.some ⟨b.1.2, b.1.2.2, b.2⟩)

variable [CompactSpace P]

variable (t) in
/-- The points `y(p)` of the levels `t(p)V` depend continuously on `p`, on the Thom space of the
complements of the `t(p)V` in their span. -/
def IsThomFamily (y : ∀ p, X.obj.space (mapIsometry (t p).toLinearIsometry V)) : Prop :=
  Continuous (thomValue (ThomBundle.map_le_imageSpan t V) y)

variable [T2Space P] {y : ∀ p, X.obj.space (mapIsometry (t p).toLinearIsometry V)}

/-- Continuous families are the sections. -/
theorem isThomFamily_iff : IsThomFamily t y ↔
    ∃ s : ThomSection.Level t X V, ∀ p, ThomSection.evalLevel t X V p s = y p := by
  constructor
  · refine fun h => ⟨⟨⟨_, h⟩, rfl⟩, fun p => ?_⟩
    refine (X.property _ _ (ThomBundle.map_le_imageSpan t V p)).injective
      (Subtype.ext (ContinuousMap.ext fun w => ?_))
    refine (ThomSection.structureMap_evalLevel t X V p _ w).trans ?_
    induction w using OnePoint.rec with
    | infty => exact (X.obj.structureMap_infty _ _ _ _).symm
    | coe w => rfl
  · rintro ⟨s, hs⟩
    obtain rfl : (fun p => ThomSection.evalLevel t X V p s) = y := funext hs
    refine s.1.continuous.congr fun q => ?_
    induction q using OnePoint.rec with
    | infty => exact s.2
    | coe b => exact ThomSection.apply_eq_structureMap_evalLevel t X V s b

/-- Continuous families are continuous on the Thom spaces of the complements in larger levels. -/
theorem IsThomFamily.continuous_thomValue (h : IsThomFamily t y)
    (hW : ∀ p, (mapIsometry (t p).toLinearIsometry V).1 ≤ W.1) :
    Continuous (thomValue hW y) := by
  obtain ⟨s, hs⟩ := isThomFamily_iff.1 h
  obtain rfl : (fun p => ThomSection.evalLevel t X V p s) = y := funext hs
  refine (ThomSection.extend t X (iSup_le hW) s).1.continuous.congr fun q => ?_
  induction q using OnePoint.rec with
  | infty => exact (ThomSection.extend t X (iSup_le hW) s).2
  | coe b => exact ThomSection.extend_apply t X (iSup_le hW) s b

end Family

variable (X) in
/-- An action of the linear isometries on the points of a spectrum that respects base points and
structure maps and is continuous along compact Hausdorff spaces. -/
structure PointAction where
  /-- The function `X(V) → X(kV)` of an isometry `k`. -/
  act : ∀ (k : LinearIsometrySpace U U) (V : Level U),
    X.obj.space V → X.obj.space (mapIsometry k.toLinearIsometry V)
  act_base : ∀ k V, act k V (X.obj.base V) = X.obj.base _
  act_structureMap : ∀ k (V W : Level U) (h : V.1 ≤ W.1) x a,
    act k W (X.obj.structureMap V W h (x, a)) =
      (X.obj.pullback k.toLinearIsometry).structureMap V W h (act k V x, a)
  act_id : ∀ V x, act ⟨LinearIsometry.id⟩ V x ≍ x
  act_act : ∀ g h V x, act g _ (act h V x) ≍
    act ⟨g.toLinearIsometry.comp h.toLinearIsometry⟩ V x
  isThomFamily_act : ∀ {P : Type u} [TopologicalSpace P] [CompactSpace P] [T2Space P]
    (t : C(P, LinearIsometrySpace U U)) (V : Level U) (x : C(P, X.obj.space V)),
    IsThomFamily t fun p => act (t p) V (x p)

namespace PointAction

variable (α : PointAction X)

section Sections

variable {P : Type u} [TopologicalSpace P] [CompactSpace P] [T2Space P]
  (t : C(P, LinearIsometrySpace U U))

/-- The section `p ↦ t(p) x` of a point `x`. -/
def sectionOf (V : Level U) (x : X.obj.space V) : ThomSection.Level t X V :=
  (isThomFamily_iff.1 (α.isThomFamily_act t V (.const _ x))).choose

theorem evalLevel_sectionOf (x : X.obj.space V) (p : P) :
    ThomSection.evalLevel t X V p (α.sectionOf t V x) = α.act (t p) V x :=
  (isThomFamily_iff.1 (α.isThomFamily_act t V (.const _ x))).choose_spec p

/-- The section of a point depends continuously on the point, along compact Hausdorff spaces. -/
theorem continuous_sectionOf {Q : Type u} [TopologicalSpace Q] [CompactSpace Q] [T2Space Q]
    (z : C(Q, X.obj.space V)) : Continuous fun q => α.sectionOf t V (z q) := by
  refine continuous_induced_rng.2 (ContinuousMap.continuous_of_continuous_uncurry _ ?_)
  let j : Q × ThomBundle.Bundle t V (ThomBundle.imageSpan t V) ≃ₜ
      ThomBundle.Bundle (t.comp .snd : C(Q × P, _)) V (ThomBundle.imageSpan t V) :=
    { toFun := fun r => ⟨((r.1, r.2.1.1), r.2.1.2), r.2.2⟩
      invFun := fun r => (r.1.1.1, ⟨(r.1.1.2, r.1.2), r.2⟩)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  refine (((α.isThomFamily_act (t.comp .snd) V (z.comp .fst)).continuous_thomValue
    fun p => ThomBundle.map_le_imageSpan t V p.2).comp
      (FunctionSpectrum.continuous_pair j)).congr ?_
  rintro ⟨q, w⟩
  induction w using OnePoint.rec with
  | infty => exact (α.sectionOf t V (z q)).2.symm
  | coe b =>
    refine Eq.trans ?_
      (ThomSection.apply_eq_structureMap_evalLevel t X V (α.sectionOf t V (z q)) b).symm
    rw [evalLevel_sectionOf]
    rfl

variable {α} (hX : IsTested X.obj)

/-- A family of isometries acts by a map from `X` to the sections. -/
def sectionsHom : X.obj ⟶ (ThomSection.sections t X).obj :=
  have hb (V : Level U) : α.sectionOf t V (X.obj.base V) = (ThomSection.sections t X).obj.base V :=
    ThomSection.level_ext t X fun p => (α.evalLevel_sectionOf t _ p).trans
      ((α.act_base _ V).trans ((ThomSection.eval t X p).map_base V).symm)
  have hs (V W : Level U) (h : V.1 ≤ W.1) (x a) :
      α.sectionOf t W (X.obj.structureMap V W h (x, a)) =
        (ThomSection.sections t X).obj.structureMap V W h (α.sectionOf t V x, a) :=
    ThomSection.level_ext t X fun p => by
      refine (α.evalLevel_sectionOf t _ p).trans ((α.act_structureMap _ V W h x a).trans ?_)
      refine Eq.trans ?_ ((ThomSection.eval t X p).map_structureMap V W h _).symm
      exact congrArg (fun y => (X.obj.pullback (t p).toLinearIsometry).structureMap V W h (y, a))
        (α.evalLevel_sectionOf t x p).symm
  { map := fun V => ⟨α.sectionOf t V, hX (ThomSection.sections t X) (fun V => α.sectionOf t V) hb hs
      (fun _ _ _ _ _ z => α.continuous_sectionOf t z) V⟩
    map_base := hb
    map_structureMap := fun V W h p => hs V W h p.1 p.2 }

end Sections

variable {α} (hX : IsTested X.obj)

/-- An isometry acts by a map of spectra. -/
def actHom (k : LinearIsometrySpace U U) : X.obj ⟶ X.obj.pullback k.toLinearIsometry where
  map V := ⟨α.act k V, ((ThomSection.evalLevel (.const PUnit k) X V ⟨⟩).comp
    ((sectionsHom (α := α) (.const PUnit k) hX).map V)).continuous.congr fun x =>
      α.evalLevel_sectionOf (.const PUnit k) x ⟨⟩⟩
  map_base := α.act_base k
  map_structureMap V W h p := α.act_structureMap k V W h p.1 p.2

variable (α) in
/-- The map `ℒ(1) ⋉ X → X` of an action. -/
def twisted : TwistedHom (ContinuousMap.id (LinearIsometrySpace U U)) X.obj X.obj where
  hom := α.actHom hX
  continuous_thom K hK V W hW := by
    have : CompactSpace ↥K := isCompact_iff_compactSpace.1 hK
    refine ((ThomSection.continuous_thom_of_hom (SphereLSpectrum.familyIncl K) X
      (sectionsHom (α := α) (SphereLSpectrum.familyIncl K) hX) V W fun k => hW k.1 k.2).comp
      (((SphereLSpectrum.moveThomHomeomorph (K := K) V W).onePointCongr.continuous.comp
        continuous_fst).prodMk continuous_snd)).congr fun q => ?_
    obtain ⟨z, x⟩ := q
    induction z using OnePoint.rec with
    | infty => rfl
    | coe z =>
      exact congrArg (fun y => X.obj.structureMap _ W (hW _ z.2.1)
        (y, OnePoint.some ⟨z.1.2, z.1.2.2, z.2.2⟩))
          (α.evalLevel_sectionOf (SphereLSpectrum.familyIncl K) x ⟨z.1.1, z.2.1⟩)

variable (𝕃 : LinearIsometriesMonad.{u, u} U)

variable (α) in
/-- The structure map `𝕃X → X` of an action. -/
def structureHom : 𝕃.toMonad.obj X ⟶ X := (𝕃.universal X X (α.twisted hX)).choose

theorem structureHom_ι (k : LinearIsometrySpace U U) (V : Level U) (x : X.obj.space V) :
    (α.structureHom hX 𝕃).hom.map (mapIsometry k.toLinearIsometry V) (((𝕃.ι X).hom k).map V x) =
      α.act k V x :=
  DFunLike.congr_fun ((𝕃.universal X X (α.twisted hX)).choose_spec.1 k V) x

open SphereLSpectrum (hom_map_heq monad_hom_ext)

variable (α) in
/-- The `𝕃`-spectrum of an action of the isometries on a spectrum that is tested by compact
Hausdorff spaces. -/
def toLSpectrum : LSpectrum 𝕃 where
  A := X
  a := α.structureHom hX 𝕃
  unit := by
    refine ObjectProperty.hom_ext _ (Prespectrum.Hom.ext (funext fun V => ContinuousMap.ext fun x =>
      eq_of_heq ?_))
    refine (hom_map_heq (α.structureHom hX 𝕃) (Subtype.ext (Submodule.map_id V.1).symm)
      (𝕃.η_eq X V x)).trans ?_
    exact (heq_of_eq (structureHom_ι hX 𝕃 ⟨LinearIsometry.id⟩ V x)).trans (α.act_id V x)
  assoc := by
    refine monad_hom_ext 𝕃 fun g V z => ?_
    let L : 𝕃.toMonad.obj X ⟶ (Spectrum.pullback g.toLinearIsometry).obj X :=
      ObjectProperty.homMk ((𝕃.ι (𝕃.toMonad.obj X)).hom g) ≫
        (Spectrum.pullback g.toLinearIsometry).map (𝕃.toMonad.μ.app X ≫ α.structureHom hX 𝕃)
    let R : 𝕃.toMonad.obj X ⟶ (Spectrum.pullback g.toLinearIsometry).obj X :=
      ObjectProperty.homMk ((𝕃.ι (𝕃.toMonad.obj X)).hom g) ≫
        (Spectrum.pullback g.toLinearIsometry).map
          (𝕃.toMonad.map (α.structureHom hX 𝕃) ≫ α.structureHom hX 𝕃)
    suffices L = R from congrArg (fun F => F.hom.map V z) this
    refine monad_hom_ext 𝕃 fun h W x => eq_of_heq ?_
    refine (hom_map_heq (α.structureHom hX 𝕃) (Subtype.ext (Submodule.map_comp _ _ W.1).symm)
      (𝕃.μ_eq X g h W x)).trans ?_
    refine (heq_of_eq (structureHom_ι hX 𝕃 ⟨_⟩ W x)).trans ((α.act_act g h W x).symm.trans ?_)
    refine heq_of_eq (Eq.symm ((congrArg _ (𝕃.map_ι (α.structureHom hX 𝕃) g
      (mapIsometry h.toLinearIsometry W) _)).trans ((structureHom_ι hX 𝕃 g _ _).trans ?_)))
    exact congrArg (α.act g _) (structureHom_ι hX 𝕃 h W x)

/-- The isometries act on the points of the `𝕃`-spectrum as given. -/
theorem act_toLSpectrum (k : LinearIsometrySpace U U) (V : Level U) (x : X.obj.space V) :
    LSpectrum.act (α.toLSpectrum hX 𝕃) k V x = α.act k V x :=
  structureHom_ι hX 𝕃 k V x

end PointAction

section OfLSpectrum

variable {P Q : Type u} [TopologicalSpace P] [TopologicalSpace Q] [CompactSpace Q]

/-- Thom spaces over compact spaces are natural. -/
theorem continuous_map_bundle (t : C(P, LinearIsometrySpace U U)) (f : C(Q, P)) (V W : Level U) :
    Continuous (OnePoint.map fun b : ThomBundle.Bundle (t.comp f) V W =>
      (⟨(f b.1.1, b.1.2), b.2⟩ : ThomBundle.Bundle t V W)) := by
  have hc : Continuous fun b : ThomBundle.Bundle (t.comp f) V W =>
      (⟨(f b.1.1, b.1.2), b.2⟩ : ThomBundle.Bundle t V W) := by fun_prop
  refine OnePoint.continuous_map hc ((Filter.hasBasis_coclosedCompact.tendsto_iff
    Filter.hasBasis_coclosedCompact).2 fun C hC => ⟨_, ⟨hC.1.preimage hc, ?_⟩, fun _ h => h⟩)
  have hD := isCompact_univ (X := Q) |>.prod
    (hC.2.image (continuous_snd.comp continuous_subtype_val))
  exact ((ThomBundle.isClosed_bundle (t.comp f) V W).isClosedEmbedding_subtypeVal.isCompact_preimage
    hD).of_isClosed_subset (hC.1.preimage hc) fun b hb => ⟨trivial, _, hb, rfl⟩

variable {𝕃 : LinearIsometriesMonad.{u, u} U} (M : LSpectrum 𝕃)

/-- The isometries act continuously on an `𝕃`-spectrum along compact spaces. -/
theorem isThomFamily_act (t : C(Q, LinearIsometrySpace U U)) (V : Level U)
    (x : C(Q, M.A.obj.space V)) : IsThomFamily t fun q => LSpectrum.act M (t q) V (x q) := by
  let K := Set.range t
  have : CompactSpace ↥K := isCompact_iff_compactSpace.1 (isCompact_range t.continuous)
  let s : C(Q, ↥K) := ⟨fun q => ⟨t q, q, rfl⟩, by fun_prop⟩
  let W := ThomBundle.imageSpan t V
  have hW : ∀ k ∈ K, (mapIsometry k.toLinearIsometry V).1 ≤ W.1 := by
    rintro _ ⟨q, rfl⟩
    exact ThomBundle.map_le_imageSpan t V q
  let g : C(Q × OnePoint (ThomBundle.Bundle t V W), M.A.obj.space W) :=
    ⟨_, (SAlgebra.continuous_thom_act M K (isCompact_range t.continuous) V W hW).comp
      (((SphereLSpectrum.moveThomHomeomorph V W).symm.onePointCongr.continuous.comp
        ((continuous_map_bundle (SphereLSpectrum.familyIncl K) s V W).comp continuous_snd)).prodMk
          (x.continuous.comp continuous_fst))⟩
  refine (FunctionSpectrum.continuous_elim_graph (continuous_fst.comp continuous_subtype_val) g
    fun _ => rfl).congr fun q => ?_
  induction q using OnePoint.rec <;> rfl

end OfLSpectrum

end ComplementaryLemmas.LinearSmash
