import Canon.Lemmas.DerivedGeometry.SupportConditions.FiniteDimension.StableGenerators
import Mathlib.Algebra.Module.FinitePresentation
import Mathlib.CategoryTheory.Category.Preorder
import Mathlib.RingTheory.RingHom.Flat

/-!
# The system of coherent submodules of a cartesian module

Over a noetherian groupoid nerve a cartesian module is, at every nonempty set at once, the
directed union of cartesian submodules whose values are finitely presented.

## Main results

* `DerivedGeometry.SupportConditions.NerveModule.IsCartesian.exists_coherent_exhaustion`
* `DerivedGeometry.SupportConditions.NerveModule.IsCartesian.finitePresentation_eval`
* `DerivedGeometry.SupportConditions.NerveModule.exists_coherent_exhaustion_functions`
-/

open CategoryTheory Limits Opposite FintypeCat

universe u

namespace DerivedGeometry.SupportConditions.NerveModule

open ChangeOfRings ModuleCat

variable {U : FintypeCat.{0} ⥤ CommRingCat.{u}} {M : NerveModule U}

/-- The values of a cartesian module at nonempty sets are finitely presented when the value at
the point is. -/
theorem IsCartesian.finitePresentation_eval (hM : IsCartesian M)
    [Module.FinitePresentation (U.obj point) ((eval U point).obj M)] {S : FintypeCat.{0}} (s : S) :
    Module.FinitePresentation (U.obj S) ((eval U S).obj M) := by
  let f := (U.map (vertex s)).hom
  have := hM S s
  let e : (ModuleCat.extendScalars f).obj ((eval U point).obj M) ≃ₗ[U.obj S] (eval U S).obj M :=
    (asIso ((baseChange U (vertex s)).app M)).toLinearEquiv
  have : Module.FinitePresentation (U.obj S)
      ((ModuleCat.extendScalars f).obj ((eval U point).obj M)) := by
    let : Algebra (U.obj point) (U.obj S) := f.toAlgebra
    exact inferInstanceAs (Module.FinitePresentation (U.obj S)
      (TensorProduct (U.obj point) (U.obj S) ((eval U point).obj M)))
  exact Module.finitePresentation_of_surjective e.toLinearMap e.surjective
    (by rw [LinearEquiv.ker]; exact Submodule.fg_bot)

/-- The translates of a submodule at the point lie in the span of its values at the other
point. -/
def IsTranslationStable (M : NerveModule U)
    (P : Submodule (U.obj point) ((eval U point).obj M)) : Prop :=
  ∀ x ∈ P, transition M (inlHom point point) x ∈ Submodule.span
    (U.obj ((appendRight point).obj point)) (transition M (inrHom point point) '' P)

/-- The sum of two stable submodules is stable. -/
theorem IsTranslationStable.sup {P Q : Submodule (U.obj point) ((eval U point).obj M)}
    (hP : IsTranslationStable M P) (hQ : IsTranslationStable M Q) :
    IsTranslationStable M (P ⊔ Q) := by
  intro x hx
  obtain ⟨p, hp, q, hq, rfl⟩ := Submodule.mem_sup.1 hx
  rw [map_add]
  exact add_mem (Submodule.span_mono (Set.image_mono (SetLike.coe_subset_coe.2 le_sup_left))
      (hP p hp))
    (Submodule.span_mono (Set.image_mono (SetLike.coe_subset_coe.2 le_sup_right)) (hQ q hq))

section

variable (hM : IsCartesian M)
include hM

/-- The largest cartesian submodule in a stable submodule has it as value at the point. -/
theorem range_vanishingSubmodule_eq {P : Submodule (U.obj point) ((eval U point).obj M)}
    (hP : IsTranslationStable M P) :
    LinearMap.range ((eval U point).map
      (kernel.ι (toPush hM PUnit.unit (ModuleCat.ofHom P.mkQ)))).hom = P := by
  refine le_antisymm ?_ fun v hv ↦ ?_
  · rintro _ ⟨y, rfl⟩
    exact (Submodule.Quotient.mk_eq_zero P).1
      (map_vanishingSubmodule hM (ModuleCat.ofHom P.mkQ) y)
  · exact exists_vanishingSubmodule_eq hM (ModuleCat.ofHom P.mkQ)
      (Submodule.span_mono (Set.image_mono fun x hx ↦ (Submodule.Quotient.mk_eq_zero P).2 hx)
        (hP v hv))

variable (hU : IsGroupoidNerve U)
include hU

/-- An element lies in a finite stable submodule. -/
theorem exists_fg_isTranslationStable [IsNoetherianRing (U.obj point)]
    (x : (eval U point).obj M) :
    ∃ P : Submodule (U.obj point) ((eval U point).obj M),
      P.FG ∧ IsTranslationStable M P ∧ x ∈ P := by
  obtain ⟨K, j, -, hK, hfin, hmem⟩ := exists_finite_submodule hM hU {x}
  refine ⟨LinearMap.range ((eval U point).map j).hom,
    Module.Finite.iff_fg.1 (Module.Finite.range _), ?_, hmem x (Finset.mem_singleton_self x)⟩
  rintro _ ⟨y, rfl⟩
  have nat : ∀ (f : point ⟶ (appendRight point).obj point) (y : (eval U point).obj K),
      transition M f ((eval U point).map j y) =
        (eval U _).map j (transition K f y) := fun f y ↦
    (DFunLike.congr_fun (congrArg AddCommGrpCat.Hom.hom (((underlying U).map j).naturality f))
      y).symm
  rw [nat]
  obtain ⟨N, -, hN⟩ := exists_fg_translates hK y
  generalize transition K (inlHom point point) y = p at hN ⊢
  induction hN using Submodule.span_induction with
  | mem p hp =>
    obtain ⟨y', -, rfl⟩ := hp
    exact Submodule.subset_span ⟨_, LinearMap.mem_range_self _ y', nat _ y'⟩
  | zero => rw [map_zero]; exact zero_mem _
  | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
  | smul r a _ ha => rw [map_smul]; exact Submodule.smul_mem _ r ha

/-- **A cartesian module is the directed union of cartesian submodules with finitely presented
values**, at every nonempty set. -/
theorem IsCartesian.exists_coherent_exhaustion [IsNoetherianRing (U.obj point)] :
    ∃ (ι : Type u) (_ : Preorder ι) (_ : IsDirectedOrder ι) (_ : Nonempty ι)
      (V : ι ⥤ NerveModule U) (i : V ⟶ (Functor.const ι).obj M),
      (∀ a, Mono (i.app a)) ∧ (∀ a, IsCartesian (V.obj a)) ∧
      (∀ a (S : FintypeCat.{0}), S →
        Module.FinitePresentation (U.obj S) ((eval U S).obj (V.obj a))) ∧
      ∀ (S : FintypeCat.{0}), S → ∀ x : (eval U S).obj M,
        ∃ a y, (eval U S).map (i.app a) y = x := by
  let ι := {P : Submodule (U.obj point) ((eval U point).obj M) //
    P.FG ∧ IsTranslationStable M P}
  have hdir : IsDirectedOrder ι := ⟨fun P Q ↦
    ⟨⟨P.1 ⊔ Q.1, P.2.1.sup Q.2.1, P.2.2.sup Q.2.2⟩,
      le_sup_left (a := P.1), le_sup_right (b := Q.1)⟩⟩
  let φ (P : ι) : (eval U point).obj M ⟶
      ModuleCat.of (U.obj point) ((eval U point).obj M ⧸ P.1) := ModuleCat.ofHom P.1.mkQ
  have hw : ∀ P Q : ι, P ≤ Q →
      kernel.ι (toPush hM PUnit.unit (φ P)) ≫ toPush hM PUnit.unit (φ Q) = 0 := fun P Q h ↦ by
    let χ : ModuleCat.of (U.obj point) ((eval U point).obj M ⧸ P.1) ⟶
        (restrictScalars (U.map (𝟙 point)).hom).obj
          (ModuleCat.of (U.obj point) ((eval U point).obj M ⧸ Q.1)) :=
      ofSemilinearAddHom (Submodule.factor h).toAddMonoidHom fun r x ↦ by
        rw [U.map_id]
        exact (Submodule.factor h).map_smul r x
    rw [← toPush_pushMap hM PUnit.unit PUnit.unit (𝟙 point) (φ P) (φ Q) χ fun m ↦ ?_,
      kernel.condition_assoc, zero_comp]
    exact congrArg Q.1.mkQ (DFunLike.congr_fun (congrArg AddCommGrpCat.Hom.hom
      (M.presheaf.map_id (op (op point)))) m).symm
  let V : ι ⥤ NerveModule U :=
    { obj := fun P ↦ vanishingSubmodule hM (φ P)
      map := fun {P Q} f ↦ kernel.lift _ (kernel.ι _) (hw P Q (leOfHom f))
      map_id := fun P ↦ (cancel_mono (kernel.ι _)).1
        ((kernel.lift_ι _ _ _).trans (Category.id_comp _).symm)
      map_comp := fun f g ↦ (cancel_mono (kernel.ι _)).1 (by
        simp only [Category.assoc, kernel.lift_ι]) }
  let i : V ⟶ (Functor.const ι).obj M :=
    { app := fun P ↦ kernel.ι _
      naturality := fun P Q f ↦ (kernel.lift_ι _ _ _).trans (Category.comp_id _).symm }
  have hV : ∀ P, IsCartesian (V.obj P) := fun P ↦ isCartesian_vanishingSubmodule hM (φ P) hU
  have hrange : ∀ P : ι, LinearMap.range ((eval U point).map (i.app P)).hom = P.1 := fun P ↦
    range_vanishingSubmodule_eq hM P.2.2
  have hmono : ∀ P, Mono (i.app P) := fun P ↦ inferInstanceAs (Mono (kernel.ι _))
  refine ⟨ι, inferInstance, hdir, ⟨⊥, Submodule.fg_bot, fun x hx ↦ ?_⟩, V, i, hmono, hV,
    fun P S s ↦ ?_, fun S s x ↦ ?_⟩
  · rw [(Submodule.mem_bot _).1 hx, map_zero]
    exact zero_mem _
  · have : IsNoetherian (U.obj point) P.1 := isNoetherian_of_fg_of_noetherian P.1 P.2.1
    have := hmono P
    have : Module.Finite (U.obj point) ((eval U point).obj (V.obj P)) :=
      Module.Finite.of_injective (((eval U point).map (i.app P)).hom.codRestrict P.1
          fun y ↦ (hrange P).le ⟨y, rfl⟩)
        fun y y' h ↦ injective_eval_map (i.app P) point (congrArg Subtype.val h)
    have := Module.finitePresentation_of_finite (U.obj point) ((eval U point).obj (V.obj P))
    exact (hV P).finitePresentation_eval s
  · obtain ⟨z, rfl⟩ := (hM.bijective_liftAddHom (vertex s) PUnit.unit).surjective x
    have hcomp : ∀ {P Q : ι} (h : P ≤ Q) y, (eval U S).map (i.app Q)
        ((eval U S).map (V.map (homOfLE h)) y) = (eval U S).map (i.app P) y := fun {P Q} h y ↦ by
      rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, kernel.lift_ι]
    induction z using TensorProduct.induction_on with
    | zero => exact ⟨⟨⊥, Submodule.fg_bot, fun x hx ↦ by
        rw [(Submodule.mem_bot _).1 hx, map_zero]; exact zero_mem _⟩, 0,
        (map_zero _).trans (map_zero _).symm⟩
    | tmul c₀ m =>
      let c : U.obj S := c₀
      obtain ⟨P, hP, hP', hm⟩ := exists_fg_isTranslationStable hM hU m
      obtain ⟨y, hy⟩ := (hrange ⟨P, hP, hP'⟩).ge hm
      refine ⟨⟨P, hP, hP'⟩, c • transition (V.obj ⟨P, hP, hP'⟩) (vertex s) y, ?_⟩
      refine (((eval U S).map (i.app _)).hom.map_smul c _).trans
        (Eq.trans ?_ (liftAddHom_tmul ((restriction U (vertex s)).app M) c m).symm)
      refine congrArg (c • ·) (Eq.trans ?_ (congrArg (transition M (vertex s)) hy))
      exact DFunLike.congr_fun (congrArg AddCommGrpCat.Hom.hom
        (((underlying U).map (i.app _)).naturality (vertex s))) y
    | add a b ha hb =>
      obtain ⟨P, y, hy⟩ := ha
      obtain ⟨Q, y', hy'⟩ := hb
      obtain ⟨R, hR, hR'⟩ := hdir.directed P Q
      refine ⟨R, (eval U S).map (V.map (homOfLE hR)) y + (eval U S).map (V.map (homOfLE hR')) y',
        ?_⟩
      exact (map_add _ _ _).trans ((congrArg₂ (· + ·) ((hcomp hR y).trans hy)
        ((hcomp hR' y').trans hy')).trans (map_add _ a b).symm)

end

/-- The functions at a set with a point added are flat over those at the set. -/
theorem flat_inlHom {S : FintypeCat.{0}} (s : S) (hU : IsGroupoidNerve U) :
    (U.map (inlHom S point)).hom.Flat := by
  have stable : (RingHom.toMorphismProperty fun {R S} [CommRing R] [CommRing S] (f : R →+* S) =>
      f.Flat).IsStableUnderCobaseChange :=
    RingHom.isStableUnderCobaseChange_toMorphismProperty_iff.2
      RingHom.Flat.isStableUnderBaseChange
  refine MorphismProperty.of_isPushout
    (P := RingHom.toMorphismProperty fun {R S} [CommRing R] [CommRing S] (f : R →+* S) => f.Flat)
    (hU.isPushout S point s) ?_
  rw [show inlHom point point = vertex (S := (appendRight point).obj point) (Sum.inl PUnit.unit)
    from FintypeCat.hom_ext _ _ fun _ ↦ rfl]
  exact hU.flat _ _

/-- The regular module pushed forward from the point is given by functions. -/
theorem bijective_toFunctions (S : FintypeCat.{0}) :
    Function.Bijective (toFunctions (U := U) S) := by
  let P : ModuleCat.{u} (U.obj point) := ModuleCat.of _ (U.obj point)
  let one : Extend (inrHom S point) P :=
    (1 : U.obj ((appendRight point).obj S)) ⊗ₜ[U.obj point,(U.map (inrHom S point)).hom]
      (1 : U.obj point)
  have h : ∀ z, z = toFunctions (U := U) S z • one := DFunLike.congr_fun
    (show AddMonoidHom.id _ =
      (AddMonoidHom.mk' (fun c : U.obj ((appendRight point).obj S) ↦ c • one)
        fun a b ↦ add_smul a b one).comp (toFunctions (U := U) S) from
    extendScalars_addHom_ext fun c a ↦ by
      change _ = toFunctions (U := U) S _ • one
      rw [toFunctions_tmul, mul_smul]
      refine (tmul_eq_smul_extendUnitAddHom (U.map (inrHom S point)) P c a).trans
        (congrArg (c • ·) ?_)
      have ha : a • (1 : U.obj point) = a := mul_one a
      conv_lhs => rw [← ha]
      exact toSemilinearAddHom_smul
        ((extendRestrictScalarsAdj (U.map (inrHom S point)).hom).unit.app P) a (1 : U.obj point))
  refine ⟨fun z z' hz ↦ by rw [h z, h z', hz], fun c ↦ ⟨c • one, ?_⟩⟩
  rw [toFunctions_smul]
  exact (congrArg (c * ·) (toFunctions_tmul S 1 1)).trans (by rw [map_one, mul_one, mul_one])

/-- **The functions at sets with a point added are the directed union of cartesian submodules
with finitely presented values.** Over a regular noetherian nerve these are the coherent subsheaves
of the functions pushed forward from the atlas, and they are perfect. -/
theorem exists_coherent_exhaustion_functions (hU : IsGroupoidNerve U)
    [IsNoetherianRing (U.obj point)] :
    ∃ (ι : Type u) (_ : Preorder ι) (_ : IsDirectedOrder ι) (_ : Nonempty ι)
      (V : ι ⥤ NerveModule U)
      (p : ∀ a (S : FintypeCat.{0}),
        (eval U S).obj (V.obj a) →+ U.obj ((appendRight point).obj S)),
      (∀ a, IsCartesian (V.obj a)) ∧
      (∀ a (S : FintypeCat.{0}), S →
        Module.FinitePresentation (U.obj S) ((eval U S).obj (V.obj a))) ∧
      (∀ a S (r : U.obj S) x, p a S (r • x) = U.map (inlHom S point) r * p a S x) ∧
      (∀ a {S S' : FintypeCat.{0}} (f : S ⟶ S') x,
        p a S' (transition (V.obj a) f x) = U.map ((appendRight point).map f) (p a S x)) ∧
      (∀ {a b} (h : a ≤ b) S x, p b S ((eval U S).map (V.map (homOfLE h)) x) = p a S x) ∧
      (∀ a S, Function.Injective (p a S)) ∧
      ∀ (S : FintypeCat.{0}), S → ∀ c, ∃ a x, p a S x = c := by
  let M := push U point (ModuleCat.of (U.obj point) (U.obj point))
  obtain ⟨ι, o, hd, hne, V, i, hi, hV, hfp, hunion⟩ :=
    (isCartesian_push point _ hU : IsCartesian M).exists_coherent_exhaustion hU
  let p : ∀ a (S : FintypeCat.{0}),
      (eval U S).obj (V.obj a) →+ U.obj ((appendRight point).obj S) :=
    fun a S ↦ (toFunctions S).comp ((eval U S).map (i.app a)).hom.toAddMonoidHom
  refine ⟨ι, o, hd, hne, V, p, hV, hfp, fun a S r x ↦ ?_, fun a S S' f x ↦ ?_,
    fun {a b} h S x ↦ ?_, fun a S ↦ ?_, fun S s c ↦ ?_⟩
  · exact (congrArg (toFunctions S) (((eval U S).map (i.app a)).hom.map_smul r x)).trans
      (toFunctions_smul S (U.map (inlHom S point) r) _)
  · exact (congrArg (toFunctions S') (DFunLike.congr_fun (congrArg AddCommGrpCat.Hom.hom
      (((underlying U).map (i.app a)).naturality f)) x)).trans (toFunctions_pushStep f _)
  · refine congrArg (toFunctions S) ?_
    change (eval U S).map (i.app b) ((eval U S).map (V.map (homOfLE h)) x) = _
    rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, i.naturality]
    rfl
  · have := hi a
    exact (bijective_toFunctions S).1.comp (injective_eval_map (i.app a) S)
  · obtain ⟨z, rfl⟩ := (bijective_toFunctions S).2 c
    obtain ⟨a, x, hx⟩ := hunion S s z
    exact ⟨a, x, congrArg (toFunctions S) hx⟩

end DerivedGeometry.SupportConditions.NerveModule
