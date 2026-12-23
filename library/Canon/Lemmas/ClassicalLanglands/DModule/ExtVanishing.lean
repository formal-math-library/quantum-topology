/-
Extensions of holonomic D-modules in an affine chart.
-/
import Canon.Lemmas.ClassicalLanglands.DModule.ChartDimension
import Canon.Lemmas.ClassicalLanglands.DModule.Serre
import Canon.Lemmas.ClassicalLanglands.DifferentialFrame.ExtVanishing
import Canon.Lemmas.LanglandsStatement.ExtensionByZero.ChartCover
import Canon.Lemmas.LanglandsStatement.Semipurity.OpenAcyclic
import Canon.Lemmas.LanglandsStatement.Semipurity.OpenBase

/-!
# Extensions of holonomic D-modules in an affine chart

On an affine open `U` with `n` coordinates the extensions of the extension by zero of a coherent
D-module `M` by a quasi-coherent one `W` are those of the modules of sections over `U`. When
`W(U)` is free on one generator, as for the operators twisted by a line bundle, and the
characteristic variety of `M(U)` has dimension at most `n`, they vanish away from degree `n`;
for every coherent `M` they vanish above degree `n`.

## Main results

* `ClassicalLanglands.sectionsIso_localExtModule`
* `ClassicalLanglands.nonempty_linearEquiv_ext_extendByZero`
* `ClassicalLanglands.subsingleton_ext_extendByZero`
* `ClassicalLanglands.subsingleton_ext_extendByZero_of_lt`
-/

universe u

noncomputable section

open AlgebraicGeometry CategoryTheory Abelian DerivedGeometry LanglandsStatement Opposite
  SheafOfModules

namespace ClassicalLanglands

section Sections

variable {X : TopCat.{u}} {R : Sheaf (Opens.grothendieckTopology X) RingCat.{u}}
  [HasExt.{u} (SheafOfModules.{u} R)] (W : SheafOfModules.{u} R) (U : TopologicalSpace.Opens X)

/-- The degree zero extensions of the free sheaf on an open are the sections over it, linearly
for the ring of the open. -/
def sectionsIso_localExtModule :
    localExtModule U U.isOpen.isLocallyClosed W 0 ≅ W.val.obj (op U) :=
  LinearEquiv.toModuleIso
    (X₁ := LocalExt U U.isOpen.isLocallyClosed W 0)
    { Semipurity.sectionsEquiv (hY := U.isOpen.isLocallyClosed) (V := U) subset_rfl with
      map_smul' := fun a x => Semipurity.sectionsEquiv_smul subset_rfl a x }

end Sections

/-- Extensions over a ring by a free module of rank one vanish if they do over another name of the
ring. -/
theorem subsingleton_ext_of_ringCat {D : Type u} [Ring D] {S : RingCat.{u}}
    [HasExt.{u} (ModuleCat.{u} S)] (hS : RingCat.of D = S) {M L : ModuleCat.{u} S}
    (e : L ≅ ModuleCat.of S S) {N : ModuleCat.{u} D} (hN : N ≍ M) {i : ℕ}
    (h : ∀ [HasExt.{u} (ModuleCat.{u} D)], Subsingleton (Ext.{u} N (ModuleCat.of D D) i)) :
    Subsingleton (Ext.{u} M L i) := by
  subst hS
  obtain rfl := eq_of_heq hN
  exact DifferentialFrame.subsingleton_ext_of_iso (Iso.refl _) e fun y => h.elim y 0

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}
  [HasExt.{u} (SheafOfModules.{u} (differentialOperatorSheaf X))]
  {W : SheafOfModules.{u} (differentialOperatorSheaf X)} {U : X.left.Opens}

attribute [local instance] sectionsAlgebra

omit [HasExt.{u} (SheafOfModules.{u} (differentialOperatorSheaf X))] in
/-- Extensions of the sections over an open by a free module of rank one vanish if those over the
ring of differential operators do. -/
theorem subsingleton_ext_sectionsAt
    [HasExt.{u} (ModuleCat.{u} ((differentialOperatorSheaf X).obj.obj (op U)))]
    {M : SheafOfModules.{u} (differentialOperatorSheaf X)}
    {L : ModuleCat.{u} ((differentialOperatorSheaf X).obj.obj (op U))}
    (e : L ≅ ModuleCat.of _ ((differentialOperatorSheaf X).obj.obj (op U))) {i : ℕ}
    (h : ∀ [HasExt.{u} (ModuleCat.{u} (differentialOperatorsOn X U))],
      Subsingleton (Ext.{u} (C := ModuleCat.{u} (differentialOperatorsOn X U)) (dSections M U)
        (ModuleCat.of _ (differentialOperatorsOn X U)) i)) :
    Subsingleton (Ext.{u} ((sectionsAt U).obj M) L i) :=
  @subsingleton_ext_of_ringCat _ (differentialOperatorsOn X U).toRing
    ((differentialOperatorSheaf X).obj.obj (op U)) _ rfl ((sectionsAt U).obj M) L e
    (dSections M U) HEq.rfl i h

attribute [local instance] operatorsRing

variable [CharZero k] [Smooth X.hom]
  [HasExt.{u} (ModuleCat.{u} ((differentialOperatorSheaf X).obj.obj (op U)))]

/-- On an affine open with Noetherian operators the extensions by a quasi-coherent module of the
extension by zero of a coherent one are those of the modules of sections. -/
theorem nonempty_linearEquiv_ext_extendByZero (hU : IsAffineOpen U)
    [IsNoetherianRing (differentialOperatorsOn X U)] (hW : isQuasicoherentDModule X W)
    {M : SheafOfModules.{u} (differentialOperatorSheaf X)} (hM : IsCoherentDModule M) (i : ℕ) :
    Nonempty (Ext.{u} ((LanglandsStatement.extendByZero U.isOpen.isLocallyClosed).obj M) W i ≃ₗ[k]
      Ext.{u} ((sectionsAt U).obj M) (localExtModule U U.isOpen.isLocallyClosed W 0) i) := by
  have hgen : ∀ q, q ≠ 0 → Subsingleton (Ext.{u}
      ((LanglandsStatement.extendByZero U.isOpen.isLocallyClosed).obj
        (freeOn (differentialOperatorSheaf X) U)) W q) := fun q hq => by
    obtain ⟨p, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hq
    have := Semipurity.subsingleton_ext_freeOn_of_isAffineOpen
      (structureToDifferentialOperatorSheaf X) hU W hW p
    exact Semipurity.subsingleton_localExt_of_subset subset_rfl
  have h := nonempty_linearEquiv_chart (k := k) U U.isOpen.isLocallyClosed W 0 hU subset_rfl
    hgen hM i
  rwa [Nat.zero_add] at h

/-- **Concentration of the dual of a holonomic module.** If `W(U)` is free on one generator and
the characteristic variety of `M(U)` has dimension at most `n`, the extensions of the extension
by zero of `M` by `W` vanish away from degree `n`. -/
theorem subsingleton_ext_extendByZero (hU : IsAffineOpen U) {n : ℕ}
    (c : CoordinateSystem k Γ(X.left, U) (Fin n)) (hW : isQuasicoherentDModule X W)
    (eW : (sectionsAt U).obj W ≅ ModuleCat.of _ ((differentialOperatorSheaf X).obj.obj (op U)))
    {M : SheafOfModules.{u} (differentialOperatorSheaf X)} (hM : IsCoherentDModule M)
    (hdimM : (differentialFrameOn X hU c).HasCharDimLE (dSections M U) n) {i : ℕ} (hi : i ≠ n) :
    Subsingleton
      (Ext.{u} ((LanglandsStatement.extendByZero U.isOpen.isLocallyClosed).obj M) W i) := by
  have := smooth_sections (k := k) hU
  have := finiteType_sections (X := X) hU
  have := isNoetherianRing_sections (X := X) hU
  have : IsRegularRing Γ(X.left, U) := (Algebra.smooth_iff_isRegularRing k _).1 inferInstance
  have : IsNoetherianRing (differentialOperatorsOn X U) :=
    isNoetherianRing_differentialOperatorsOn U hU c
  obtain ⟨e⟩ := nonempty_linearEquiv_ext_extendByZero hU hW hM i
  have := subsingleton_ext_sectionsAt (M := M) (sectionsIso_localExtModule W U ≪≫ eW)
    (hdimM.subsingleton_ext (isCoordinate_differentialFrameOn hU c) (fun Q _ => inferInstance)
      (fun Q _ => c.height_add_ringKrullDim_quotient_mvPolynomial Q) (Iso.refl _) hi)
  exact @Equiv.subsingleton _ _ e.toEquiv this

/-- **Amplitude of the dual.** If `W(U)` is free on one generator, the extensions of the extension
by zero of a coherent module by `W` vanish above degree `n`. -/
theorem subsingleton_ext_extendByZero_of_lt (hU : IsAffineOpen U) {n : ℕ}
    (c : CoordinateSystem k Γ(X.left, U) (Fin n)) (hW : isQuasicoherentDModule X W)
    (eW : (sectionsAt U).obj W ≅ ModuleCat.of _ ((differentialOperatorSheaf X).obj.obj (op U)))
    {M : SheafOfModules.{u} (differentialOperatorSheaf X)} (hM : IsCoherentDModule M) {i : ℕ}
    (hi : n < i) :
    Subsingleton
      (Ext.{u} ((LanglandsStatement.extendByZero U.isOpen.isLocallyClosed).obj M) W i) := by
  have := smooth_sections (k := k) hU
  have := finiteType_sections (X := X) hU
  have := isNoetherianRing_sections (X := X) hU
  have : IsRegularRing Γ(X.left, U) := (Algebra.smooth_iff_isRegularRing k _).1 inferInstance
  have : IsNoetherianRing (differentialOperatorsOn X U) :=
    isNoetherianRing_differentialOperatorsOn U hU c
  have : Module.Finite (differentialOperatorsOn X U) (dSections M U) := hM.finite hU
  obtain ⟨e⟩ := nonempty_linearEquiv_ext_extendByZero hU hW hM i
  have := subsingleton_ext_sectionsAt (M := M) (sectionsIso_localExtModule W U ≪≫ eW)
    (DifferentialFrame.subsingleton_ext_of_lt (Φ := differentialFrameOn X hU c)
      (isCoordinate_differentialFrameOn hU c) (fun Q _ => inferInstance)
      (fun Q _ => c.height_add_ringKrullDim_quotient_mvPolynomial Q) (Iso.refl _) hi)
  exact @Equiv.subsingleton _ _ e.toEquiv this

end ClassicalLanglands
