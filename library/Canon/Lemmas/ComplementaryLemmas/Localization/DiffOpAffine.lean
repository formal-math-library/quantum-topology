import Canon.Lemmas.ComplementaryLemmas.Localization.DiffOpEtale
import Canon.Lemmas.ClassicalLanglands.Coherent.Quasicoherent.SheafificationSection
import Canon.AlgebraicGeometry.DModule.GlobalSections
import Mathlib.AlgebraicGeometry.Morphisms.Etale

/-!
# Differential operators on the affine open subsets of a scheme

Let `X` be a scheme with a map from a ring `k` to its functions.  Restriction of functions between
affine open subsets is étale, so a differential operator on an affine open subset extends to exactly
one family of operators on the smaller affine open subsets.  If the functions on affine open subsets
are noetherian and of finite type over `k`, the operators on a basic open subset are the
localization of those on the affine open subset.

## Main results

* `ComplementaryLemmas.Localization.exists_family`: a differential operator on an affine open subset is a
  section of the presheaf of differential operators.
* `ComplementaryLemmas.Localization.isLocalizingPresheaf_diffOpModules`: restriction to basic open subsets
  is localization.
-/

universe u

noncomputable section

open CategoryTheory TopologicalSpace Opposite AlgebraicGeometry Scheme

set_option backward.isDefEq.respectTransparency false

namespace ComplementaryLemmas.Localization

variable {k : Type u} [CommRing k] {X : Scheme.{u}} {ι : k →+* Γ(X, ⊤)}

/-- Restriction of functions between open subsets. -/
abbrev restrict {U V : X.Opens} (h : V ≤ U) : Γ(X, U) →+* Γ(X, V) :=
  (X.presheaf.map (homOfLE h).op).hom

theorem restrict_restrict {U V W : X.Opens} (h : V ≤ U) (h' : W ≤ V) (s : Γ(X, U)) :
    restrict h' (restrict h s) = restrict (h'.trans h) s :=
  congr($(X.presheaf.map_comp (homOfLE h).op (homOfLE h').op).hom s).symm

/-- Restriction of functions between affine open subsets is étale. -/
theorem formallyEtale_restrict {U V : X.Opens} (hU : IsAffineOpen U) (hV : IsAffineOpen V)
    (h : V ≤ U) : (restrict h).FormallyEtale := by
  have h₀ := (HasRingHomProperty.appLE @Etale (𝟙 X) inferInstance ⟨U, hU⟩ ⟨V, hV⟩ h).formallyEtale
  rwa [show Hom.appLE (𝟙 X) U V h = X.presheaf.map (homOfLE h).op by simp [Hom.appLE]] at h₀

/-- A family of differential operators on the affine open subsets of an affine open subset is
determined by its member on the whole subset. -/
theorem families_ext {U : X.Opens} (hU : IsAffineOpen U) {P P' : diffOpFamilies X ι U}
    (h : P.1 ⟨⟨U, hU⟩, le_rfl⟩ = P'.1 ⟨⟨U, hU⟩, le_rfl⟩) : P = P' := by
  refine Subtype.ext (funext fun W ↦ ?_)
  refine IsDiffOp.ext_of_formallyEtale (φ := restrict W.2)
    (ι := (restrict le_top).comp ι) (ι' := (restrict le_top).comp ι) ?_
    (formallyEtale_restrict hU W.1.2 W.2) (P.2.1 W) (P'.2.1 W) fun a ↦ ?_
  · ext c
    exact restrict_restrict _ _ _
  · exact (P.2.2 ⟨⟨U, hU⟩, le_rfl⟩ W W.2 a).symm.trans
      ((congrArg (fun Q : AddMonoid.End Γ(X, U) ↦ restrict W.2 (Q a)) h).trans
        (P'.2.2 ⟨⟨U, hU⟩, le_rfl⟩ W W.2 a))

/-- A differential operator on an affine open subset extends to a family. -/
theorem exists_family {U : X.Opens} (hU : IsAffineOpen U) {Q : AddMonoid.End Γ(X, U)}
    (hQ : IsDiffOp ((restrict le_top).comp ι) Q) :
    ∃ P : diffOpFamilies X ι U, P.1 ⟨⟨U, hU⟩, le_rfl⟩ = Q := by
  have hι {V W : X.Opens} (h : W ≤ V) : (restrict h).comp ((restrict le_top).comp ι) =
      (restrict le_top).comp ι := by
    ext c
    exact restrict_restrict _ _ _
  choose P hP hPQ using fun W : {W : X.affineOpens // W.1 ≤ U} ↦
    hQ.exists_extension (hι W.2) (formallyEtale_restrict hU W.1.2 W.2)
  refine ⟨⟨P, hP, fun W W' h f ↦ ?_⟩, ?_⟩
  · obtain ⟨R, hR, hRP⟩ := (hP W).exists_extension (hι h) (formallyEtale_restrict W.1.2 W'.1.2 h)
    have : R = P W' := (hR.ext_of_formallyEtale (hι W'.2)
      (formallyEtale_restrict hU W'.1.2 W'.2) (hP W')) fun a ↦ by
        rw [hPQ, ← restrict_restrict W.2 h, hRP, hPQ, restrict_restrict]
    rw [← this]
    exact (hRP f).symm
  · refine (hP ⟨⟨U, hU⟩, le_rfl⟩).ext_of_formallyEtale (hι le_rfl)
      (formallyEtale_restrict hU hU le_rfl) hQ fun a ↦ ?_
    have h₀ (a : Γ(X, U)) : restrict le_rfl a = a := congr($(X.presheaf.map_id _).hom a)
    exact (hPQ _ a).trans (by rw [h₀, h₀])

variable (X ι) in
/-- The presheaf of differential operators as a presheaf of modules over the functions. -/
def diffOpModules : X.PresheafOfModules :=
  (PresheafOfModules.restrictScalars (toDiffOpPresheaf X ι)).obj
    (PresheafOfModules.unit (diffOpPresheaf X ι))

/-- Sections of a presheaf of modules as a module over the functions. -/
local instance (P : X.PresheafOfModules) (U : X.Opens) :
    Module Γ(X, U) (P.presheaf.obj (op U)) := (P.obj (op U)).isModule

variable (X ι) in
/-- Restriction of families of differential operators. -/
abbrev restrictFamily {U V : X.Opens} (h : V ≤ U) : diffOpFamilies X ι U →+* diffOpFamilies X ι V :=
  ((diffOpPresheaf X ι).map (homOfLE h).op).hom

variable (X ι) in
/-- Functions as families of differential operators. -/
abbrev functionFamily (U : X.Opens) : Γ(X, U) →+* diffOpFamilies X ι U :=
  ((toDiffOpPresheaf X ι).app (op U)).hom

/-- The differential operators on a basic open subset are the localization. -/
theorem isLocalizingPresheaf_diffOpModules [IsLocallyNoetherian X]
    (hι : ∀ U : X.Opens, IsAffineOpen U → ((restrict (le_top : U ≤ ⊤)).comp ι).FiniteType) :
    Modules.IsLocalizingPresheaf (diffOpModules X ι) := by
  intro U hU f
  have hf := hU.isLocalization_basicOpen f
  have hcomp : (restrict (X.basicOpen_le f)).comp ((restrict le_top).comp ι) =
      (restrict le_top).comp ι := by
    ext c
    exact restrict_restrict _ _ _
  have : IsNoetherianRing Γ(X, U) := IsLocallyNoetherian.component_noetherian ⟨U, hU⟩
  have hr (r : Γ(X, U)) : restrict le_rfl r = r := congr($(X.presheaf.map_id _).hom r)
  refine (RingHom.isBaseChangeMap_iff_of_away f hf fun r x ↦
    PresheafOfModules.map_smul (diffOpModules X ι) (homOfLE (X.basicOpen_le f)).op r x).2
    ⟨fun (y : diffOpFamilies X ι (X.basicOpen f)) ↦ ?_, fun (x : diffOpFamilies X ι U) hx ↦ ?_⟩
  · obtain ⟨m, P, hP, hPy⟩ :=
      IsDiffOp.exists_lift hcomp f hf (hι U hU) (y.2.1 ⟨⟨_, hU.basicOpen f⟩, le_rfl⟩)
    obtain ⟨x, hx⟩ := exists_family hU hP
    have key : restrictFamily X ι (X.basicOpen_le f) x =
        functionFamily X ι _ (restrict (X.basicOpen_le f) f ^ m) * y := by
      refine families_ext (hU.basicOpen f) (IsDiffOp.ext_of_formallyEtale hcomp
        (formallyEtale_restrict hU (hU.basicOpen f) (X.basicOpen_le f))
        ((restrictFamily X ι (X.basicOpen_le f) x).2.1 ⟨⟨_, hU.basicOpen f⟩, le_rfl⟩)
        ((functionFamily X ι _ (restrict (X.basicOpen_le f) f ^ m) * y).2.1
          ⟨⟨_, hU.basicOpen f⟩, le_rfl⟩) fun a ↦ ?_)
      refine (x.2.2 ⟨⟨U, hU⟩, le_rfl⟩ ⟨⟨_, hU.basicOpen f⟩, X.basicOpen_le f⟩
        (X.basicOpen_le f) a).symm.trans ?_
      refine (congrArg (fun Q : AddMonoid.End Γ(X, U) ↦ restrict (X.basicOpen_le f) (Q a)) hx).trans
        ((hPy a).trans ?_)
      exact congrArg (· * _) congr($(X.presheaf.map_id _).hom _).symm
    exact ⟨m, x, key⟩
  · obtain ⟨m, hm⟩ := IsDiffOp.exists_pow_mul_eq_zero f hf (hι U hU) (x.2.1 ⟨⟨U, hU⟩, le_rfl⟩)
      fun a ↦ by
        have := DFunLike.congr_fun (congrFun (congrArg Subtype.val hx)
          ⟨⟨_, hU.basicOpen f⟩, le_rfl⟩) (restrict (X.basicOpen_le f) a)
        exact (x.2.2 ⟨⟨U, hU⟩, le_rfl⟩ ⟨⟨_, hU.basicOpen f⟩, X.basicOpen_le f⟩
          (X.basicOpen_le f) a).trans this
    have key : functionFamily X ι U (f ^ m) * x = 0 := by
      refine families_ext hU (AddMonoidHom.ext fun a ↦ ?_)
      exact (congrArg (· * _) (hr _)).trans (hm a)
    exact ⟨m, key⟩

end ComplementaryLemmas.Localization
