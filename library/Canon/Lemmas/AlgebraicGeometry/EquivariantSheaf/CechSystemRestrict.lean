import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.CechSystem
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.Presentation
import Canon.Lemmas.Algebra.Homology.AlternatingCech.Localized
import Canon.Lemmas.RingTheory.TensorLocalizationAway

/-!
# The Čech system over a smaller open of the second factor

Restriction from `V` to a smaller open `V'` maps the Čech system over `V` to that over `V'`.  If
`V'` is cut out by one function `g`, this inverts `g` on the values of a coherent module, and so on
the Čech cohomology of a complex with coherent cohomology objects.

## Main results

* `AlgebraicGeometry.GradedRingDiagram.cechRestrict`: the map.
* `AlgebraicGeometry.GradedRingDiagram.isLocalizedModule_homologyMap_cechRestrict`: localisation
  of the Čech cohomology.
-/

open CategoryTheory Limits TensorProduct

noncomputable section

namespace AlgebraicGeometry.GradedRingDiagram

variable {P Q : Type} [Preorder P] [Preorder Q] {X : GradedRingDiagram P}
  {Y : GradedRingDiagram Q} {ι : Type} (pos : Finset ι → P)
  (hpos : ∀ {S T : Finset ι}, S.Nonempty → S ⊆ T → pos S ≤ pos T) {V V' : Q} (h : V ≤ V')

/-- The functions on `V` map to those on `V'` compatibly with their inclusions. -/
theorem res_sndRing (U : P) (r : Y.ring V) :
    (X.prod Y).res (show ((U, V) : P × Q) ≤ (U, V') from ⟨le_rfl, h⟩) (sndRing X Y V U r) =
      sndRing X Y V' U (Y.res h r) := by
  refine (Algebra.TensorProduct.map_tmul _ _ (1 : X.ring U) r).trans ?_
  rw [map_one]
  rfl

variable (X) in
/-- The Čech system over `V'` as systems of modules over the functions on `V`. -/
abbrev cechSystemRestricted :
    (X.prod Y).Modules ⥤ Finset ι ⥤ ModuleCat.{0} (Y.ring V) :=
  cechSystem (X := X) (Y := Y) pos hpos V' ⋙ (Functor.whiskeringRight _ _ _).obj
    (ModuleCat.restrictScalars (Y.res h).toRingHom)

instance : (cechSystemRestricted X (Y := Y) pos hpos h).Additive where
  map_add {_ _ φ ψ} := by
    ext S : 2
    exact congrArg (ModuleCat.restrictScalars (Y.res h).toRingHom).map
      (congrArg (fun a => NatTrans.app a S)
        ((cechSystem (X := X) (Y := Y) pos hpos V').map_add (f := φ) (g := ψ))) |>.trans
      (Functor.map_add _)

instance (S : Finset ι) : PreservesFiniteLimits (cechSystemRestricted X (Y := Y) pos hpos h ⋙
    (evaluation (Finset ι) (ModuleCat.{0} (Y.ring V))).obj S) :=
  comp_preservesFiniteLimits (cechSystem (X := X) (Y := Y) pos hpos V' ⋙
    (evaluation (Finset ι) (ModuleCat.{0} (Y.ring V'))).obj S)
      (ModuleCat.restrictScalars (Y.res h).toRingHom)

instance (S : Finset ι) : PreservesFiniteColimits (cechSystemRestricted X (Y := Y) pos hpos h ⋙
    (evaluation (Finset ι) (ModuleCat.{0} (Y.ring V))).obj S) :=
  comp_preservesFiniteColimits (cechSystem (X := X) (Y := Y) pos hpos V' ⋙
    (evaluation (Finset ι) (ModuleCat.{0} (Y.ring V'))).obj S)
      (ModuleCat.restrictScalars (Y.res h).toRingHom)

/-- Restriction of the values at a set. -/
def cechRestrictApp (M : (X.prod Y).Modules) (S : Finset ι) :
    cechValue (X := X) pos V M S ⟶ (ModuleCat.restrictScalars (Y.res h).toRingHom).obj
      (cechValue (X := X) pos V' M S) :=
  ModuleCat.ofHom (Y := (ModuleCat.restrictScalars (Y.res h).toRingHom).obj
      (cechValue (X := X) pos V' M S))
    { toFun := fun x hS => totRes M (show ((pos S, V) : P × Q) ≤ (pos S, V') from ⟨le_rfl, h⟩)
        (valueAt x hS.down)
      map_add' := fun x y => funext fun hS => map_add _ (valueAt x hS.down) (valueAt y hS.down)
      map_smul' := fun r x => funext fun hS => by
        have hle : ((pos S, V) : P × Q) ≤ (pos S, V') := ⟨le_rfl, h⟩
        show totRes M hle (sndRing X Y V (pos S) r • valueAt x hS.down) =
          sndRing X Y V' (pos S) (Y.res h r) • totRes M hle (valueAt x hS.down)
        rw [LinearMap.map_smulₛₗ]
        exact congrArg (· • _) (res_sndRing h (pos S) r) }

theorem valueAt_cechRestrictApp (M : (X.prod Y).Modules) {S : Finset ι}
    (x : cechValue (X := X) pos V M S) (hS : S.Nonempty) :
    valueAt (show cechValue (X := X) pos V' M S from cechRestrictApp pos h M S x) hS =
      totRes M (show ((pos S, V) : P × Q) ≤ (pos S, V') from ⟨le_rfl, h⟩) (valueAt x hS) :=
  rfl

/-- **Restriction to a smaller open of the second factor.** -/
def cechRestrict : cechSystem (X := X) (Y := Y) pos hpos V ⟶
    cechSystemRestricted X (Y := Y) pos hpos h where
  app M :=
    { app := cechRestrictApp pos h M
      naturality := fun S T f => ModuleCat.hom_ext <| LinearMap.ext fun
          (x : cechValue (X := X) pos V M S) => valueAt_ext (V := V') fun hT => by
        show valueAt (show cechValue (X := X) pos V' M T from cechRestrictApp pos h M T
            (cechTrans pos hpos V M (leOfHom f) x)) hT =
          valueAt (cechTrans pos hpos V' M (leOfHom f)
            (show cechValue (X := X) pos V' M S from cechRestrictApp pos h M S x)) hT
        rw [valueAt_cechRestrictApp]
        by_cases hS : S.Nonempty
        · erw [cechTrans_apply pos hpos V M _ hS hT, cechTrans_apply pos hpos V' M _ hS hT,
            valueAt_cechRestrictApp, totRes_trans, totRes_trans]
        · erw [cechTrans_apply_of_empty pos hpos V M _ hS hT,
            cechTrans_apply_of_empty pos hpos V' M _ hS hT, map_zero] }
  naturality M N φ := NatTrans.ext <| funext fun S => ModuleCat.hom_ext <| LinearMap.ext fun
      (x : cechValue (X := X) pos V M S) => valueAt_ext (V := V') fun hS => by
      show totRes N (show ((pos S, V) : P × Q) ≤ (pos S, V') from ⟨le_rfl, h⟩)
          (totMap (pos S, V) φ (valueAt x hS)) =
        totMap (pos S, V') φ (totRes M
          (show ((pos S, V) : P × Q) ≤ (pos S, V') from ⟨le_rfl, h⟩) (valueAt x hS))
      exact (totRes_totMap _ φ _).symm

variable {pos h} (g : Y.ring V)
  (hg : letI := (Y.res h).toRingHom.toAlgebra; IsLocalization.Away g (Y.ring V'))

include hg in
/-- The function cutting out `V'` acts invertibly on the system over `V'`. -/
theorem isUnit_cechSystemRestricted (M : (X.prod Y).Modules) (S : Finset ι)
    (x : Submonoid.powers g) :
    IsUnit (algebraMap (Y.ring V) (Module.End (Y.ring V)
      (((cechSystemRestricted X (Y := Y) pos hpos h).obj M).obj S)) x) := by
  let := (Y.res h).toRingHom.toAlgebra
  obtain ⟨u, hu⟩ := IsLocalization.map_units (Y.ring V') x
  refine (Module.End.isUnit_iff _).2 (Function.bijective_iff_has_inverse.2
    ⟨fun y => (u⁻¹ : (Y.ring V')ˣ) • (show cechValue (X := X) pos V' M S from y),
      fun y => ?_, fun y => ?_⟩)
  · show (u⁻¹ : (Y.ring V')ˣ) • (Y.res h x • (show cechValue (X := X) pos V' M S from y)) = y
    rw [show Y.res h (x : Y.ring V) = (u : Y.ring V') from hu.symm, ← Units.smul_def,
      inv_smul_smul]
  · show Y.res h x • ((u⁻¹ : (Y.ring V')ˣ) • (show cechValue (X := X) pos V' M S from y)) = y
    rw [show Y.res h (x : Y.ring V) = (u : Y.ring V') from hu.symm, ← Units.smul_def,
      smul_inv_smul]

include hg in
/-- **Restriction inverts `g` on the values of a coherent module.** -/
theorem isLocalizedModule_cechRestrict {M : (X.prod Y).Modules} (hM : IsCoherent M)
    {S : Finset ι} (hS : S.Nonempty) :
    IsLocalizedModule (Submonoid.powers g) (((cechRestrict pos hpos h).app M).app S).hom := by
  have hle : ((pos S, V) : P × Q) ≤ (pos S, V') := ⟨le_rfl, h⟩
  have := hM.isLocalizedModule_totRes hle (sndRing X Y V (pos S) g)
    (Algebra.TensorProduct.isLocalizationAway_map (X.res le_rfl) (Y.res h) 1 g
      (by
        let := (X.res (le_refl (pos S))).toRingHom.toAlgebra
        exact IsLocalization.away_of_isUnit_of_bijective _ isUnit_one
          (Function.bijective_iff_has_inverse.2
            ⟨id, fun y => X.res_self _ y, fun y => X.res_self _ y⟩)) hg)
  refine ⟨fun x => isUnit_cechSystemRestricted hpos g hg M S x, fun y => ?_,
    fun {x₁ x₂} hx => ?_⟩
  · obtain ⟨⟨z, _, r, rfl⟩, hz⟩ := IsLocalizedModule.surj
      (Submonoid.powers (sndRing X Y V (pos S) g)) (totResHom M hle).hom
      (valueAt (show cechValue (X := X) pos V' M S from y) hS)
    refine ⟨⟨fun _ => z, ⟨g ^ r, r, rfl⟩⟩, valueAt_ext (V := V') fun hS' => ?_⟩
    refine Eq.trans ?_ hz
    show sndRing X Y V' (pos S) (Y.res h (g ^ r)) •
        valueAt (show cechValue (X := X) pos V' M S from y) hS' =
      (X.prod Y).res hle (sndRing X Y V (pos S) g ^ r) •
        valueAt (show cechValue (X := X) pos V' M S from y) hS
    rw [← map_pow (sndRing X Y V (pos S)), res_sndRing h]
  · obtain ⟨⟨_, r, rfl⟩, hr⟩ := IsLocalizedModule.exists_of_eq
      (S := Submonoid.powers (sndRing X Y V (pos S) g)) (f := (totResHom M hle).hom)
      (x₁ := valueAt x₁ hS) (x₂ := valueAt x₂ hS)
      (congrArg (fun z => valueAt (show cechValue (X := X) pos V' M S from z) hS) hx)
    refine ⟨⟨g ^ r, r, rfl⟩, valueAt_ext (V := V) fun hS' => ?_⟩
    show sndRing X Y V (pos S) (g ^ r) • valueAt x₁ hS' =
      sndRing X Y V (pos S) (g ^ r) • valueAt x₂ hS'
    rw [map_pow]
    exact hr

include hg in
/-- **Čech cohomology localises in the second factor.** -/
theorem isLocalizedModule_homologyMap_cechRestrict [LinearOrder ι] [Fintype ι]
    (K : CochainComplex (X.prod Y).Modules ℤ) (hK : ∀ p, IsCoherent (K.homology p)) (n : ℤ) :
    IsLocalizedModule (Submonoid.powers g) (HomologicalComplex.homologyMap
      ((AlternatingCech.totalOnMap (AlternatingCech.isUpperFamily_nonemptyFamily ι)
        (cechRestrict (X := X) (Y := Y) pos hpos h)).app K) n).hom :=
  AlternatingCech.isLocalizedModule_homologyMap_totalOn (Submonoid.powers g) _ _
    (fun M S x => isUnit_cechSystemRestricted hpos g hg M S x) K
    (fun _ hs p => isLocalizedModule_cechRestrict hpos g hg (hK p)
      (AlternatingCech.mem_nonemptyFamily.1 hs)) n

end AlgebraicGeometry.GradedRingDiagram
