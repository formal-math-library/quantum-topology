/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.ClassicalLanglands.DModule.DualityChartComplex
import Canon.Lemmas.ClassicalLanglands.SixOperations.Biduality.GeneratorHom
import Canon.Lemmas.ClassicalLanglands.SixOperations.Biduality.Transform

/-!
# The evaluation at the free module on a chart

Over a chart `U` with `m` coordinates the bimodule `D_X ⊗ ω⁻¹` is free of rank one for either
action, on a generator fixed by the exchange of the two actions. So a map from the free module on
`U` to the resolution of `D_X ⊗ ω⁻¹[dim]` which takes the generator to this one up to a boundary
is a quasi-isomorphism over `U`, and the evaluation at the free module on `U` is one.

## Main results

* `ClassicalLanglands.bijective_secondFactor_smul_dualityGenerator`
* `ClassicalLanglands.quasiIso_supported_of_chartValue`
* `ClassicalLanglands.quasiIso_supported_dualityEvaluation_generator`
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory Limits TopologicalSpace Opposite DerivedGeometry
  LanglandsStatement SheafOfModules CochainComplex

namespace LanglandsStatement

variable {T : TopCat.{u}} {R : Sheaf (Opens.grothendieckTopology T) RingCat.{u}} (U : Opens T)

/-- A complex mapped to its direct image from an open. -/
def complexToDirectImage (K : CochainComplex (SheafOfModules.{u} R) ℤ) :
    K ⟶ ((openDirectImage U).mapHomologicalComplex (ComplexShape.up ℤ)).obj K where
  f p := toDirectImage (sectionsSupportedInι (K.X p) U)
  comm' p q _ := SheafOfModules.hom_ext (PresheafOfModules.hom_ext fun W => ModuleCat.hom_ext
    (LinearMap.ext fun s : (K.X p).val.obj W =>
      (restrictSection_app (K.d p q) (inf_le_right : U ⊓ W.unop ≤ W.unop) s).symm))

theorem complexToDirectImage_apply (K : CochainComplex (SheafOfModules.{u} R) ℤ) (p : ℤ)
    (W : Opens T) (s : (K.X p).val.obj (op W)) :
    (((complexToDirectImage U K).f p).val.app (op W) s : (K.X p).val.obj (op (U ⊓ W))) =
      restrictSection (K.X p) inf_le_right s :=
  rfl

/-- On the open a complex is its direct image from the open. -/
theorem isIso_supported_complexToDirectImage (K : CochainComplex (SheafOfModules.{u} R) ℤ) :
    IsIso (((sectionsSupportedInFunctor U).mapHomologicalComplex (ComplexShape.up ℤ)).map
      (complexToDirectImage U K)) :=
  have : ∀ p, IsIso ((((sectionsSupportedInFunctor U).mapHomologicalComplex
      (ComplexShape.up ℤ)).map (complexToDirectImage U K)).f p) := fun p =>
    isIso_sectionsSupportedInMap U ((complexToDirectImage U K).f p) fun V hV => by
      refine Function.bijective_iff_has_inverse.2
        ⟨fun t : (K.X p).val.obj (op (U ⊓ V)) => restrictSection (K.X p) (le_inf hV le_rfl) t,
          fun s => ?_, fun t => ?_⟩
      · exact (restrictSection_restrictSection (K.X p) (le_inf hV le_rfl) inf_le_right s).trans
          (restrictSection_self _ _)
      · exact (restrictSection_restrictSection (K.X p) inf_le_right (le_inf hV le_rfl)
          (show (K.X p).val.obj (op (U ⊓ V)) from t)).trans (restrictSection_self _ _)
  HomologicalComplex.Hom.isIso_of_components _

end LanglandsStatement

namespace ClassicalLanglands

section

variable {C D ι : Type*} [Category* C] [Category* D] [HasZeroMorphisms D] [CategoryWithHomology D]
  {c : ComplexShape ι}

/-- Equal functors into complexes take the same maps to quasi-isomorphisms. -/
private lemma quasiIso_map_of_eq {G G' : C ⥤ HomologicalComplex D c} (h : G = G') {K L : C}
    {a : K ⟶ L} (ha : QuasiIso (G'.map a)) : QuasiIso (G.map a) :=
  h ▸ ha

/-- A functor into complexes takes a composite to a quasi-isomorphism if it does so with the first
factor and inverts the second. -/
private lemma quasiIso_map_of_heq_comp (G : C ⥤ HomologicalComplex D c) {K L M M' : C} {t : K ⟶ M}
    {a : K ⟶ L} {b : L ⟶ M'} (hM : M = M') (h : t ≍ a ≫ b) (ha : QuasiIso (G.map a))
    (hb : IsIso (G.map b)) : QuasiIso (G.map t) := by
  subst hM
  rw [eq_of_heq h, G.map_comp]
  infer_instance

/-- A map is a quasi-isomorphism after a functor into complexes if this takes a factor `a` and the
composite with `a` and an isomorphism to quasi-isomorphisms. -/
private lemma quasiIso_map_of_heq_of_comp (G : C ⥤ HomologicalComplex D c) {K K' L L' M N : C}
    (hK : K = K') (hL : L = L') {t : K ⟶ L} {t' : K' ⟶ L'} (ht : t ≍ t') {a : L' ⟶ M} {b : M ⟶ N}
    [IsIso b] (ha : QuasiIso (G.map a)) (h : QuasiIso (G.map (t' ≫ a ≫ b))) :
    QuasiIso (G.map t) := by
  subst hK hL
  rw [eq_of_heq ht]
  rw [G.map_comp, G.map_comp] at h
  have : QuasiIso (G.map a ≫ G.map b) := inferInstance
  exact quasiIso_of_comp_right (G.map t') (G.map a ≫ G.map b)

/-- A map homotopic to a composite is a quasi-isomorphism after an additive functor if this inverts
the first factor and takes the second, before the change of degrees, to a quasi-isomorphism. -/
private lemma quasiIso_map_of_homotopy {A B : Type*} [Category* A] [Preadditive A] [Category* B]
    [P : Preadditive B] [CategoryWithHomology B] {hB : Abelian B} (hP : hB.toPreadditive = P)
    (F : A ⥤ B) [F.Additive] {K L M : CochainComplex A ℤ} {q : ℤ} {f : K ⟶ reindex M q}
    {a : K ⟶ reindex L q} {b : L ⟶ M} (H : Homotopy f (a ≫ reindexMap b q))
    (ha : IsIso ((F.mapHomologicalComplex (ComplexShape.up ℤ)).map a))
    (hb : QuasiIso ((F.mapHomologicalComplex (ComplexShape.up ℤ)).map b)) :
    QuasiIso ((F.mapHomologicalComplex (ComplexShape.up ℤ)).map f) := by
  subst hP
  have hb' : QuasiIso ((F.mapHomologicalComplex (ComplexShape.up ℤ)).map (reindexMap b q)) :=
    quasiIso_reindexMap ((F.mapHomologicalComplex (ComplexShape.up ℤ)).map b) q
  have h : QuasiIso ((F.mapHomologicalComplex (ComplexShape.up ℤ)).map (a ≫ reindexMap b q)) := by
    rw [Functor.map_comp]
    infer_instance
  refine ⟨fun i => ?_⟩
  rw [quasiIsoAt_iff_isIso_homologyMap, (F.mapHomotopy H).homologyMap_eq i,
    ← quasiIsoAt_iff_isIso_homologyMap]
  exact h.quasiIsoAt i

end

section

variable {T : TopCat.{u}} {R E : Sheaf (Opens.grothendieckTopology T) RingCat.{u}} {φ ψ : R ⟶ E}
  {σ : E ⟶ E} {N : SheafOfModules.{u} E} (s : N ⟶ (SheafOfModules.restrictScalars σ).obj N)

/-- A semilinear map is an involution if it is one on local generators. -/
private lemma apply_apply_of_local {A : Opens T → Type u} {t : ∀ V, A V → N.val.obj (op V)}
    (ht : ∀ {V : Opens T} (y : N.val.obj (op V)) {x : T} (_ : x ∈ V),
      ∃ (V' : Opens T) (h : V' ≤ V), x ∈ V' ∧ ∃ a, t V' a = restrictSection N h y)
    {f : ∀ V, A V → A V} (hf : ∀ V a, f V (f V a) = a)
    (h : ∀ V a, (s.val.app (op V) (t V a) : N.val.obj (op V)) = t V (f V a)) {V : Opens T}
    (y : N.val.obj (op V)) :
    (s.val.app (op V) (s.val.app (op V) y : N.val.obj (op V)) : N.val.obj (op V)) = y := by
  refine TopCat.Presheaf.IsSheaf.section_ext N.isSheaf fun x hx => ?_
  obtain ⟨V', i, hxV', a, ha⟩ := ht y hx
  refine ⟨V', i, hxV', ?_⟩
  have e := (restrictSection_app s i (s.val.app (op V) y : N.val.obj (op V))).trans
    (congrArg (s.val.app (op V')) ((restrictSection_app s i y).trans
      ((congrArg (s.val.app (op V')) ha.symm).trans (h V' a))))
  exact e.trans ((h V' (f V' a)).trans ((congrArg (t V') (hf V' a)).trans ha))

/-- If a semilinear involution exchanges two actions and fixes a section, then this is a free
generator for the one action if it is for the other. -/
private lemma bijective_smul_of_exchange (hσ : φ ≫ σ = ψ) {U V : Opens T} (hV : V ≤ U)
    (hs : ∀ y : N.val.obj (op V),
      (s.val.app (op V) (s.val.app (op V) y : N.val.obj (op V)) : N.val.obj (op V)) = y)
    {g : N.val.obj (op U)} (hg : (s.val.app (op U) g : N.val.obj (op U)) = g)
    (hb : Function.Bijective fun P : R.obj.obj (op V) =>
      (φ.hom.app (op V) P • restrictSection N hV g : N.val.obj (op V))) :
    Function.Bijective fun P : R.obj.obj (op V) =>
      (ψ.hom.app (op V) P • restrictSection N hV g : N.val.obj (op V)) := by
  subst hσ
  have h : Function.Bijective fun y : N.val.obj (op V) =>
      (s.val.app (op V) y : N.val.obj (op V)) :=
    Function.bijective_iff_has_inverse.2 ⟨fun y => s.val.app (op V) y, hs, hs⟩
  have hg' := (restrictSection_app s hV g).symm.trans (congrArg (restrictSection N hV) hg)
  have e : ((fun y : N.val.obj (op V) => (s.val.app (op V) y : N.val.obj (op V))) ∘
      fun P : R.obj.obj (op V) => (φ.hom.app (op V) P • restrictSection N hV g :
        N.val.obj (op V))) =
      fun P => ((φ ≫ σ).hom.app (op V) P • restrictSection N hV g : N.val.obj (op V)) :=
    funext fun P => ((s.val.app (op V)).hom.map_smul (φ.hom.app (op V) P) _).trans
      (congrArg (fun y : N.val.obj (op V) => (φ ≫ σ).hom.app (op V) P • y) hg')
  exact (congrArg Function.Bijective e).mp (h.comp hb)

end

attribute [local instance] sectionsAlgebra

variable {k : Type u} [Field k] [CharZero k] (X : Over (Spec (CommRingCat.of k))) [Smooth X.hom]

/-- The two actions commute. -/
private lemma factors_commute (W : (Opens (X.left.toPresheafedSpace.carrier : TopCat))ᵒᵖ)
    (P Q : (differentialOperatorSheaf X).obj.obj W) :
    (firstFactor X).hom.app W P * (secondFactor X).hom.app W Q =
      (secondFactor X).hom.app W Q * (firstFactor X).hom.app W P :=
  firstFactor_mul_secondFactor X W.unop P Q

/-- The complex `D_X ⊗ ω⁻¹[dim]` with the second action. -/
abbrev secondDualityComplex :
    CochainComplex (SheafOfModules.{u}
      (J := @Opens.grothendieckTopology _ X.left.toPresheafedSpace.carrier.str)
      (differentialOperatorSheaf X)) ℤ :=
  ((SheafOfModules.restrictScalars (secondFactor X)).mapHomologicalComplex _).obj (dualityComplex X)

/-- `D_X ⊗ ω⁻¹[dim]` with the second action into its resolution on an open. -/
def toSecondTarget (U : X.left.Opens) : secondDualityComplex X ⟶
    SheafHomComplex.secondTarget (dualityResolution X) U (secondFactor X) :=
  ((SheafOfModules.restrictScalars (secondFactor X)).mapHomologicalComplex _).map
      (dualityResolutionι X) ≫ complexToDirectImage U _

theorem quasiIso_supported_toSecondTarget (U : X.left.Opens) :
    QuasiIso (((sectionsSupportedInFunctor U).mapHomologicalComplex (ComplexShape.up ℤ)).map
      (toSecondTarget X U)) := by
  refine quasiIso_map_of_heq_comp _ ?_ (L := ((SheafOfModules.restrictScalars
      (secondFactor X)).mapHomologicalComplex _).obj (dualityResolution X))
    (a := ((SheafOfModules.restrictScalars (secondFactor X)).mapHomologicalComplex _).map
      (dualityResolutionι X)) ?_
    (SheafHomComplex.quasiIso_supported_map _ (quasiIso_map_of_eq ?_
      (SheafHomComplex.quasiIso_restrictScalars (ψ := secondFactor X) _ (dualityResolutionι X))))
    (isIso_supported_complexToDirectImage U _)
  exacts [rfl, HEq.rfl, rfl]

variable {X} {m : ℕ} {U : X.left.Opens} (hU : IsAffineOpen U)
  (c : CoordinateSystem k Γ(X.left, U) (Fin m)) (hn : U ≤ dimensionLocus X m)

/-- The second action on the generator identifies `D_X` with `D_X ⊗ ω⁻¹` in a chart. -/
theorem bijective_secondFactor_smul_dualityGenerator {V : X.left.Opens} (hV : V ≤ U) :
    Function.Bijective fun P : differentialOperatorsOn X V =>
      ((secondFactor X).hom.app (op V) P •
        restrictSection (dualityTarget X) hV (dualityGenerator hU c hn) :
          (dualityTarget X).val.obj (op V)) :=
  bijective_smul_of_exchange (dualityTargetSwap X) (firstFactor_biOperatorSwap X) hV
    (apply_apply_of_local (dualityTargetSwap X) (exists_dualityTargetSection_eq X)
      (fun _ => swapFormHom_swapFormHom) (dualityTargetSwap_dualityTargetSection X))
    (dualityTargetSwap_dualityGenerator hU c hn) (bijective_smul_dualityGenerator hU c hn hV)

/-- Away from the degree of the dimension the complex vanishes over the chart. -/
theorem isZero_supported_secondDualityComplex (hn : U ≤ dimensionLocus X m) {j : ℤ}
    (hj : j ≠ -(m : ℤ)) : IsZero (sectionsSupportedIn ((secondDualityComplex X).X j) U) := by
  refine isZero_of_stalkAb _ fun x => ?_
  by_cases hx : x ∈ U
  · have := isIso_stalkAb_sectionsSupportedInι ((secondDualityComplex X).X j) hx
    exact (isZero_stalkAb_sectionsSupportedIn (dualityTarget X)
      (notMem_dualityLocus hn hj hx)).of_iso (@asIso _ _ _ _ _ this)
  · exact isZero_stalkAb_sectionsSupportedIn _ hx

/-- The generator in the degree of the dimension. -/
def chartGenerator (j : ℤ) (hj : j = -(m : ℤ)) :
    ((secondDualityComplex X).X j).val.obj (op U) :=
  show (supportedInSubmodule (dualityTarget X) (dualityLocus X j)).obj (op U) from
    ⟨dualityGenerator hU c hn, fun _ hx hxL => absurd (hj ▸ le_dualityLocus_neg hn hx) hxL⟩

/-- The image of the generator in the resolution. -/
def chartValue (j : ℤ) (hj : j = -(m : ℤ)) :
    ((SheafHomComplex.secondTarget (dualityResolution X) U (secondFactor X)).X j).val.obj (op U) :=
  ((toSecondTarget X U).f j).val.app (op U) (chartGenerator hU c hn j hj)

/-- The map from the free module on the chart given by the generator. -/
def chartHom (p q : ℤ) (hpq : q + p = -(m : ℤ)) :
    SheafHomComplex.generatorComplex (differentialOperatorSheaf X) U p ⟶
      reindex (secondDualityComplex X) q :=
  SheafHomComplex.generatorMap (C := reindex (secondDualityComplex X) q)
    (chartGenerator hU c hn (q + p) hpq) fun _ => rfl

theorem bijective_sectionHom_chartGenerator {j : ℤ} (hj : j = -(m : ℤ)) {V : X.left.Opens}
    (hV : V ≤ U) :
    Function.Bijective ((sectionHom U (chartGenerator hU c hn j hj)).val.app (op V)) := by
  let D := differentialOperatorSheaf X
  let M := (secondDualityComplex X).X j
  let f : freeOn D U ⟶ M := sectionHom U (chartGenerator hU c hn j hj)
  have hval : Function.Bijective fun s : (supportedInSubmodule (dualityTarget X)
      (dualityLocus X j)).obj (op V) => s.1 :=
    ⟨fun _ _ h => Subtype.ext h, fun t => ⟨⟨t, fun _ hx hxL =>
      absurd (hj ▸ le_dualityLocus_neg hn (hV hx)) hxL⟩, rfl⟩⟩
  have hs := bijective_smul_restrictSection (R := D) U hV
  have e : ∀ a : D.obj.obj (op V),
      (show (supportedInSubmodule (dualityTarget X) (dualityLocus X j)).obj (op V) from
        f.val.app (op V) (a • restrictSection (freeOn D U) hV (freeOnSection D U))).1 =
      ((secondFactor X).hom.app (op V) a •
        restrictSection (dualityTarget X) hV (dualityGenerator hU c hn) :
          (dualityTarget X).val.obj (op V)) := fun a => by
    have h1 : f.val.app (op V) (restrictSection (freeOn D U) hV (freeOnSection D U)) =
        restrictSection M hV (chartGenerator hU c hn j hj) :=
      (restrictSection_app f hV _).symm.trans
        (congrArg (restrictSection M hV) (sectionHom_app U _))
    exact congrArg (fun s : M.val.obj (op V) =>
      (show (supportedInSubmodule (dualityTarget X) (dualityLocus X j)).obj (op V) from s).1)
      (((f.val.app (op V)).hom.map_smul a _).trans (congrArg (a • ·) h1))
  exact (Function.Bijective.of_comp_iff' hval _).1 ((Function.Bijective.of_comp_iff _ hs).1
    ((congrArg Function.Bijective (funext e)).mpr
      (bijective_secondFactor_smul_dualityGenerator hU c hn hV)))

/-- Over the chart the generator identifies the free module with `D_X ⊗ ω⁻¹[dim]`. -/
theorem isIso_supported_chartHom (p q : ℤ) (hpq : q + p = -(m : ℤ)) :
    IsIso (((sectionsSupportedInFunctor U).mapHomologicalComplex (ComplexShape.up ℤ)).map
      (chartHom hU c hn p q hpq)) :=
  have : ∀ i, IsIso ((((sectionsSupportedInFunctor U).mapHomologicalComplex
      (ComplexShape.up ℤ)).map (chartHom hU c hn p q hpq)).f i) := fun i => by
    by_cases hi : i = p
    · subst hi
      refine isIso_sectionsSupportedInMap U ((chartHom hU c hn i q hpq).f i) fun V hV => ?_
      let e := SheafHomComplex.generatorIso (R := differentialOperatorSheaf X) U i
      have h : (chartHom hU c hn i q hpq).f i =
          e.hom ≫ sectionHom U (chartGenerator hU c hn (q + i) hpq) := by
        unfold chartHom SheafHomComplex.generatorMap
        exact HomologicalComplex.mkHomFromSingle_f _ _
      rw [h]
      let C := (SheafHomComplex.generatorComplex (differentialOperatorSheaf X) U i).X i
      let N := freeOn (differentialOperatorSheaf X) U
      exact (bijective_sectionHom_chartGenerator hU c hn hpq hV).comp
        (Function.bijective_iff_has_inverse.2 ⟨e.inv.val.app (op V),
          fun t => congrArg (fun φ : C ⟶ C => φ.val.app (op V) t) e.hom_inv_id,
          fun t => congrArg (fun φ : N ⟶ N => φ.val.app (op V) t) e.inv_hom_id⟩)
    · exact ((sectionsSupportedInFunctor U).map_isZero
        (HomologicalComplex.isZero_single_obj_X _ _ _ _ hi)).isIso
          (isZero_supported_secondDualityComplex hn (fun h => hi (by omega))) _
  HomologicalComplex.Hom.isIso_of_components _

/-- A map from the free module on the chart with the generator as its value, up to a boundary, is
a quasi-isomorphism over the chart. -/
theorem quasiIso_supported_of_chartValue {p q : ℤ} (hpq : q + p = -(m : ℤ))
    (f : SheafHomComplex.generatorComplex (differentialOperatorSheaf X) U p ⟶
      reindex (SheafHomComplex.secondTarget (dualityResolution X) U (secondFactor X)) q)
    (y : ((SheafHomComplex.secondTarget (dualityResolution X) U (secondFactor X)).X
      (q + (p - 1))).val.obj (op U))
    (h : (f.f p).val.app (op U) (SheafHomComplex.generator U p) =
      ((((SheafHomComplex.secondTarget (dualityResolution X) U (secondFactor X)).d
        (q + (p - 1)) (q + p)).val.app (op U) y + chartValue hU c hn (q + p) hpq) :
          ((SheafHomComplex.secondTarget (dualityResolution X) U (secondFactor X)).X
            (q + p)).val.obj (op U))) :
    QuasiIso (((sectionsSupportedInFunctor U).mapHomologicalComplex (ComplexShape.up ℤ)).map
      f) := by
  let g := chartHom hU c hn p q hpq ≫ reindexMap (toSecondTarget X U) q
  have hg : (g.f p).val.app (op U) (SheafHomComplex.generator U p) =
      chartValue hU c hn (q + p) hpq :=
    congrArg (((toSecondTarget X U).f (q + p)).val.app (op U))
      (SheafHomComplex.generatorMap_generator _ _)
  obtain ⟨H⟩ := SheafHomComplex.nonempty_homotopy_of_generator f g y
    (h.trans (congrArg (_ + ·) hg.symm))
  exact quasiIso_map_of_homotopy rfl _ H (isIso_supported_chartHom hU c hn p q hpq)
    (quasiIso_supported_toSecondTarget X U)

/-- The exchange on the resolution fixes the image of the generator up to a boundary. -/
theorem exists_dualityResolutionSwap_chartValue {j j' : ℤ} (hj : j = -(m : ℤ))
    (hj' : j' + 1 = j) :
    ∃ y : ((SheafHomComplex.secondTarget (dualityResolution X) U (secondFactor X)).X j').val.obj
        (op U),
      (((dualityResolutionSwap X).f j).val.app (op (U ⊓ U))
          (show ((dualityResolution X).X j).val.obj (op (U ⊓ U)) from
            chartValue hU c hn j hj) : ((dualityResolution X).X j).val.obj (op (U ⊓ U))) =
        ((((SheafHomComplex.secondTarget (dualityResolution X) U (secondFactor X)).d j' j).val.app
          (op U) y + chartValue hU c hn j hj :
            ((SheafHomComplex.secondTarget (dualityResolution X) U
              (secondFactor X)).X j).val.obj (op U)) :
          ((dualityResolution X).X j).val.obj (op (U ⊓ U))) := by
  let I := dualityResolution X
  let C := dualityComplex X
  let g : (C.X j).val.obj (op U) := chartGenerator hU c hn j hj
  let hh := dualityResolutionSwapHomotopy X
  have hc := hh.comm j
  rw [dNext_eq _ (show (ComplexShape.up ℤ).Rel j (j + 1) from rfl),
    prevD_eq _ (show (ComplexShape.up ℤ).Rel j' j from hj'),
    show C.d j (j + 1) = 0 from rfl, zero_comp, zero_add] at hc
  have hfix : ((dualityComplexSwap X).f j).val.app (op U) g = g :=
    Subtype.ext (dualityTargetSwap_dualityGenerator hU c hn)
  let t : (I.X j).val.obj (op U) := ((dualityResolutionι X).f j).val.app (op U) g
  let b : (I.X j').val.obj (op U) := (hh.hom j j').val.app (op U) g
  have e : (((dualityResolutionSwap X).f j).val.app (op U) t : (I.X j).val.obj (op U)) =
      (I.d j' j).val.app (op U) b + t :=
    (congrArg (fun φ : C.X j ⟶ (((SheafOfModules.restrictScalars
      (biOperatorSwap X)).mapHomologicalComplex (ComplexShape.up ℤ)).obj I).X j =>
        (φ.val.app (op U) g : (I.X j).val.obj (op U))) hc).trans
      (congrArg (fun s : (C.X j).val.obj (op U) => (I.d j' j).val.app (op U) b +
        (show (I.X j).val.obj (op U) from ((dualityResolutionι X).f j).val.app (op U) s)) hfix)
  refine ⟨restrictSection (I.X j') inf_le_right b, ?_⟩
  refine (restrictSection_app ((dualityResolutionSwap X).f j) inf_le_right t).symm.trans ?_
  refine (congrArg (restrictSection (I.X j) (inf_le_right : U ⊓ U ≤ U)) e).trans ?_
  exact (map_add _ _ _).trans (congrArg (· + _) (restrictSection_app (I.d j' j) inf_le_right b))

/-- The homomorphisms out of the free module on the chart are, over the chart, free on the
generator in the degree of the dimension. -/
theorem exists_chartDual :
    ∃ g : SheafHomComplex.generatorComplex (differentialOperatorSheaf X) U (-(m : ℤ)) ⟶
        SheafHomComplex.complex (φ := firstFactor X) (ψ := secondFactor X) (factors_commute X)
          (dualityResolution X)
          (SheafHomComplex.generatorComplex (differentialOperatorSheaf X) U 0),
      QuasiIso (((sectionsSupportedInFunctor U).mapHomologicalComplex (ComplexShape.up ℤ)).map g) ∧
        SheafHomComplex.valueAt (dualityResolution X) U
            ((g.f (-(m : ℤ))).val.app (op U) (SheafHomComplex.generator U (-(m : ℤ))))
            (0 + -(m : ℤ)) rfl =
          chartValue hU c hn (0 + -(m : ℤ)) (zero_add _) := by
  let f₀ := chartHom hU c hn (-(m : ℤ)) 0 (zero_add _) ≫ reindexMap (toSecondTarget X U) 0
  let v := SheafHomComplex.generatorValue (φ := firstFactor X) (ψ := secondFactor X)
    (factors_commute X) (dualityResolution X) (U := U) 0
  have hf₀ : (f₀.f (-(m : ℤ))).val.app (op U) (SheafHomComplex.generator U (-(m : ℤ))) =
      chartValue hU c hn (0 + -(m : ℤ)) (zero_add _) :=
    congrArg (((toSecondTarget X U).f _).val.app (op U))
      (SheafHomComplex.generatorMap_generator _ _)
  have hq := quasiIso_supported_of_chartValue (q := 0) hU c hn (zero_add _) f₀ 0
    (hf₀.trans ((congrArg (· + _) (map_zero _)).trans (zero_add _)).symm)
  refine ⟨f₀ ≫ inv v, ?_, ?_⟩
  · rw [Functor.map_comp]
    infer_instance
  · have e : (f₀ ≫ inv v) ≫ v = f₀ := by simp
    exact (congrArg (fun φ => (φ : _ ⟶ reindex (SheafHomComplex.secondTarget (dualityResolution X) U
      (secondFactor X)) 0).f (-(m : ℤ)) |>.val.app (op U)
        (SheafHomComplex.generator U (-(m : ℤ)))) e).trans hf₀

include hU c hn in
/-- **The evaluation at the free module on a chart is a quasi-isomorphism over the chart.** -/
theorem quasiIso_supported_dualityEvaluation_generator :
    QuasiIso (((sectionsSupportedInFunctor U).mapHomologicalComplex (ComplexShape.up ℤ)).map
      ((dualityEvaluation X).app
        (SheafHomComplex.generatorComplex (differentialOperatorSheaf X) U 0))) := by
  let I := dualityResolution X
  let K := SheafHomComplex.generatorComplex (differentialOperatorSheaf X) U 0
  obtain ⟨g, hg, hv⟩ := exists_chartDual hU c hn
  have := isKInjective_firstFactor X I
  let Hg := SheafHomComplex.complexMap (φ := firstFactor X) (ψ := secondFactor X)
    (factors_commute X) I g
  let v := SheafHomComplex.generatorValue (φ := firstFactor X) (ψ := secondFactor X)
    (factors_commute X) I (U := U) (-(m : ℤ))
  let θ := SheafHomComplex.evaluation (I := I) (dualityResolutionSwap X) (factors_commute X)
    (firstFactor_biOperatorSwap X) (secondFactor_biOperatorSwap X) K
  let w : SheafHomComplex.Sections I K (-(m : ℤ)) (firstFactor X) U :=
    (g.f (-(m : ℤ))).val.app (op U) (SheafHomComplex.generator U (-(m : ℤ)))
  have hw : ∀ (j : ℤ) (h : 0 + -(m : ℤ) = j), SheafHomComplex.valueAt I U w j h =
      chartValue hU c hn j (h.symm.trans (zero_add _)) := by
    intro j h
    subst h
    exact hv
  obtain ⟨y, hy⟩ := exists_dualityResolutionSwap_chartValue hU c hn
    (j := -(m : ℤ) + 0) (j' := -(m : ℤ) + (0 - 1)) (add_zero _) (by omega)
  have key : ((θ ≫ Hg ≫ v).f 0).val.app (op U) (SheafHomComplex.generator U 0) =
      ((((SheafHomComplex.secondTarget I U (secondFactor X)).d
        (-(m : ℤ) + (0 - 1)) (-(m : ℤ) + 0)).val.app (op U) y +
          chartValue hU c hn (-(m : ℤ) + 0) (add_zero _)) :
        ((SheafHomComplex.secondTarget I U (secondFactor X)).X (-(m : ℤ) + 0)).val.obj (op U)) := by
    refine Eq.trans ?_ hy
    let s := SheafHomComplex.generator (R := differentialOperatorSheaf X) U 0
    let z := SheafHomComplex.evaluationCochain (I := I) (K := K) (dualityResolutionSwap X)
      (factors_commute X) (secondFactor_biOperatorSwap X) 0 U s
    change SheafHomComplex.valueAt I U ((HomComplex.Cochain.ofHom g).comp z (zero_add 0))
      (-(m : ℤ) + 0) rfl = _
    have e : ((HomComplex.Cochain.ofHom g).comp z (zero_add 0)).v (-(m : ℤ)) (-(m : ℤ) + 0) rfl =
        g.f (-(m : ℤ)) ≫ SheafHomComplex.evalHom (dualityResolutionSwap X) (factors_commute X)
          (secondFactor_biOperatorSwap X) (-(m : ℤ)) 0 (-(m : ℤ) + 0) (by omega) U s := by
      rw [HomComplex.Cochain.zero_cochain_comp_v, HomComplex.Cochain.ofHom_v,
        SheafHomComplex.evaluationCochain_v, zero_mul, Int.negOnePow_zero, one_smul]
    refine (congrArg (fun φ : (SheafHomComplex.generatorComplex (differentialOperatorSheaf X) U
        (-(m : ℤ))).X (-(m : ℤ)) ⟶
        (SheafHomComplex.target (firstFactor X) I U).X (-(m : ℤ) + 0) =>
      restrictSection (I.X (-(m : ℤ) + 0))
      (le_inf inf_le_right inf_le_left : U ⊓ U ≤ U ⊓ U) (φ.val.app (op U)
        (SheafHomComplex.generator U (-(m : ℤ))))) e).trans ?_
    refine (restrictSection_self (I.X (-(m : ℤ) + 0)) _).trans ?_
    exact congrArg (((dualityResolutionSwap X).f (-(m : ℤ) + 0)).val.app (op (U ⊓ U)))
      (hw (-(m : ℤ) + 0) (by omega))
  refine quasiIso_map_of_heq_of_comp _ ?_ ?_ (t' := θ) ?_
    (SheafHomComplex.quasiIso_supported_complexMap _ I g)
    (quasiIso_supported_of_chartValue hU c hn (add_zero _) (θ ≫ Hg ≫ v) y key)
  exacts [rfl, rfl, HEq.rfl]

end ClassicalLanglands

end
