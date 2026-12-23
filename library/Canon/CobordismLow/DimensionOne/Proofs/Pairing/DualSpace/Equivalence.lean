import Canon.CobordismLow.DimensionOne.Proofs.Pairing.DualSpace.ComponentFibres
import Canon.CobordismLow.DimensionOne.Proofs.Pairing.DualSpace.Existence
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.Invariance
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.InvertibleSimplices
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.Power
import Canon.Other.Proofs.Lemmas.HigherCategory.WeakEquivalence.Fibrewise

/-!
# Evaluation of good pairings at the positive point

The good pairings fill path components, taking the positive object of a strict pairing is a
fibration, and the good pairings over a dualizable object form a space that is not empty and
contracts onto each of its points.  So evaluation at the positive point is a weak equivalence from
the good pairings onto the space of dualizable objects.

## Main results

* `CobordismLow.DimensionOne.isGoodPairing_iff_of_π₀_eq`: goodness is a property of components.
* `CobordismLow.DimensionOne.exists_equivalence_goodPairings`: the equivalence.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Limits
open HomotopicalAlgebra SSet.modelCategoryQuillen HigherCat HigherCat.NUpleSimplicialSpace
open Canon (mapSpace componentsSubcomplex componentsLift)

namespace CobordismLow.DimensionOne

open Local

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 1}

/-- Goodness of pairings only depends on the component. -/
theorem isGoodPairing_iff_of_π₀_eq (hC : IsSymmetricMonoidalComplete C)
    {Z W : (coherentNat dualBase (Functor.uncurry.obj C)) _⦋0⦌}
    (h : SSet.π₀.mk Z = SSet.π₀.mk W) : IsGoodPairing hC Z ↔ IsGoodPairing hC W := by
  rw [SSet.π₀.mk_eq_mk_iff] at h
  induction h with
  | rel a b e => exact isGoodPairing_iff_of_edge hC e.some
  | refl a => rfl
  | symm a b _ ih => exact ih.symm
  | trans a b c _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- The components of good pairings. -/
def goodClasses (hC : IsSymmetricMonoidalComplete C) :
    Set (SSet.π₀ (coherentNat dualBase (Functor.uncurry.obj C))) :=
  {c | ∃ Z, SSet.π₀.mk Z = c ∧ IsGoodPairing hC Z}

/-- A component is one of good pairings exactly when a pairing in it is good. -/
theorem mem_goodClasses (hC : IsSymmetricMonoidalComplete C)
    (Z : (coherentNat dualBase (Functor.uncurry.obj C)) _⦋0⦌) :
    SSet.π₀.mk Z ∈ goodClasses hC ↔ IsGoodPairing hC Z :=
  ⟨fun ⟨_, e, h⟩ => (isGoodPairing_iff_of_π₀_eq hC e).1 h, fun h => ⟨Z, rfl, h⟩⟩

/-- The good pairings are a union of components. -/
theorem goodPairings_eq_componentsSubcomplex (hC : IsSymmetricMonoidalComplete C) :
    goodPairings hC = componentsSubcomplex _ (goodClasses hC) := by
  ext Δ s
  constructor
  · intro h v
    exact (mem_goodClasses hC _).2 (h v)
  · intro h v
    exact (mem_goodClasses hC _).1 (h v)

/-- Taking the positive point is a weak equivalence from components of universal pairings onto
components of dualizable points, each of which is the positive point of such a pairing. -/
theorem isWeakEquivalence_components_positive {G : Diagram} (hG : Canon.IsInjectivelyFibrant G)
    (hA : IsSymmetricMonoidalComplete (levelsOf G))
    [SSet.KanComplex (mapSpace (corep (Index.mk 1 0)) G)] {S : Set (SSet.π₀ (mapSpace dualBase G))}
    {D : Set (SSet.π₀ (mapSpace (corep (Index.mk 1 0)) G))}
    (hS : ∀ y, SSet.π₀.mk y ∈ S → IsUniversalArrow (levelsOf G) (pairingHom y))
    (hD : ∀ z, SSet.π₀.mk z ∈ D →
      IsDualizable hA.1 ((Canon.mapSpace.evalCorep (Index.mk 1 0) G).hom.app (op ⦋0⦌) z))
    (hex : ∀ z, SSet.π₀.mk z ∈ D →
      ∃ y, SSet.π₀.mk y ∈ S ∧ (Canon.mapSpace.precomp positivePoint G).app (op ⦋0⦌) y = z)
    (ψ : (componentsSubcomplex _ S : SSet.{0}) ⟶ (componentsSubcomplex _ D : SSet.{0}))
    (hψ : ψ ≫ (componentsSubcomplex _ D).ι =
      (componentsSubcomplex _ S).ι ≫ Canon.mapSpace.precomp positivePoint G) :
    Canon.IsWeakEquivalence ψ := by
  let P := Canon.mapSpace.precomp positivePoint G
  have : Fibration P := Canon.mapSpace.fibration_precomp positivePoint hG
  have hPψ : ∀ y, P.app (op ⦋0⦌) ((componentsSubcomplex _ S).ι.app _ y) =
      (componentsSubcomplex _ D).ι.app (op ⦋0⦌) (ψ.app _ y) := fun y =>
    (ConcreteCategory.congr_hom (NatTrans.congr_app hψ (op ⦋0⦌)) y).symm
  have hSD : ∀ y, SSet.π₀.mk y ∈ S → SSet.π₀.mk (P.app (op ⦋0⦌) y) ∈ D := fun y hy => by
    obtain ⟨y', rfl⟩ : ∃ y' : (componentsSubcomplex _ S : SSet.{0}) _⦋0⦌,
        (componentsSubcomplex _ S).ι.app _ y' = y :=
      ⟨⟨y, fun i => (Subsingleton.elim (SimplexCategory.const ⦋0⦌ ⦋0⦌ i) (𝟙 _)) ▸
        (by rwa [op_id, Functor.map_id_apply])⟩, rfl⟩
    rw [hPψ]
    exact Canon.π₀_mk_mem_of_componentsSubcomplex D _
  obtain rfl : D = SSet.mapπ₀ P '' S := by
    refine Set.ext fun c => ⟨fun hc => ?_, ?_⟩
    · obtain ⟨z, rfl⟩ := c.mk_surjective
      obtain ⟨y, hy, rfl⟩ := hex z hc
      exact ⟨_, hy, SSet.mapπ₀_mk _ _⟩
    · rintro ⟨c, hc, rfl⟩
      obtain ⟨y, rfl⟩ := c.mk_surjective
      rw [SSet.mapπ₀_mk]
      exact hSD y hc
  obtain rfl : ψ = componentsLift (SSet.mapπ₀ P '' S) ((componentsSubcomplex _ S).ι ≫ P)
      fun z => (⟨_, Canon.π₀_mk_mem_of_componentsSubcomplex _ z, SSet.mapπ₀_mk _ _⟩ :
        _ ∈ SSet.mapπ₀ P '' S) :=
    (cancel_mono (componentsSubcomplex _ (SSet.mapπ₀ P '' S)).ι).1
      (hψ.trans (Canon.componentsLift_ι _ _ _).symm)
  refine isWeakEquivalence_componentsLift_of_isHomotopic P S fun o K f u₀ h₀ hf => ?_
  have ho : P.app (op ⦋0⦌) ((pullback.fst P _).app _ u₀) = o :=
    (ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.condition
      (f := P) (g := SSet.const (X := Δ[0]) o)) (op ⦋0⦌)) u₀).trans
        (HigherCat.const_app_vertex o _)
  exact isHomotopic_const_of_forall_isUniversalArrow hG hA (by
      exact (congrArg (fun v => IsDualizable hA.1
        ((Canon.mapSpace.evalCorep (Index.mk 1 0) G).hom.app (op ⦋0⦌) v))
        (SSet.yonedaEquiv_const o)).mpr (hD _ (ho ▸ hSD _ h₀)))
    f u₀ (hS _ h₀) fun k => hS _ (hf k)

/-- Evaluation at the positive point is a weak equivalence from the good pairings onto the space
of dualizable objects. -/
theorem exists_equivalence_goodPairings (hC : IsSymmetricMonoidalComplete C) :
    ∃ ev : (goodPairings hC : SSet.{0}) ⟶ (dualizableCore hC : SSet.{0}),
      ev ≫ (dualizableCore hC).ι = (goodPairings hC).ι ≫
          coherentNat.evalAt (G := Functor.uncurry.obj C) (Index.mk 1 0) dualBase.positive ∧
        IsWeakEquivalence ev := by
  let U := Functor.uncurry.obj C
  let G : Diagram := model C
  have hA : IsSymmetricMonoidalComplete (levelsOf G) := isSymmetricMonoidalComplete_model hC
  let θ := Bridge.coherentNatIso dualBase U
  let P := Canon.mapSpace.precomp positivePoint G
  let κ : mapSpace (corep (Index.mk 1 0)) G ⟶ (C.obj (1 : ℕ)).core :=
    (Canon.mapSpace.evalCorep (Index.mk 1 0) G).hom ≫
      Canon.InjectiveReplacement.counit U (Index.mk 1 0)
  have hiso : ∀ {K L : SSet.{0}} (e : K ≅ L), Canon.IsWeakEquivalence e.hom := fun e =>
    Canon.IsWeakEquivalence.of_isIso e.hom
  have hκ : Canon.IsWeakEquivalence κ :=
    (hiso (Canon.mapSpace.evalCorep (Index.mk 1 0) G)).comp
      (isWeakEquivalence_counit U (Index.mk 1 0))
  have hT := isTarget_of_isSymmetricMonoidalComplete hC
  have : SSet.KanComplex (C.obj (1 : ℕ)).core := hT.kan (Index.mk 1 0)
  have : SSet.KanComplex (mapSpace dualBase G) := kanComplex_mapSpace_model hT _
  have : SSet.KanComplex (mapSpace (corep (Index.mk 1 0)) G) :=
    kanComplex_mapSpace_model hT _
  have : SSet.KanComplex (coherentNat dualBase U) :=
    Bridge.kanComplex_coherentNat dualBase hT.kan
  -- the components
  let D : Set (SSet.π₀ (C.obj (1 : ℕ)).core) := dualizableClasses hC.1
  let D' : Set (SSet.π₀ (mapSpace (corep (Index.mk 1 0)) G)) := {c | SSet.mapπ₀ κ c ∈ D}
  let S : Set (SSet.π₀ (mapSpace dualBase G)) :=
    {c | ∃ Z, SSet.π₀.mk (θ.hom.app _ Z) = c ∧ IsGoodPairing hC Z}
  have hθ : ∀ c, c ∈ goodClasses hC ↔ SSet.mapπ₀ θ.hom c ∈ S := fun c => by
    obtain ⟨W, rfl⟩ := SSet.π₀.mk_surjective c
    rw [mem_goodClasses, SSet.mapπ₀_mk]
    refine ⟨fun h => ⟨W, rfl, h⟩, fun ⟨Z, hZ, h⟩ => (isGoodPairing_iff_of_π₀_eq hC ?_).1 h⟩
    exact (hiso θ).bijective_mapπ₀.1
      ((SSet.mapπ₀_mk _ _).trans (hZ.trans (SSet.mapπ₀_mk _ _).symm))
  have cancel : ∀ {K L : SSet.{0}} (i : K ≅ L) (v : L _⦋0⦌),
      i.hom.app (op ⦋0⦌) (i.inv.app _ v) = v := fun i v =>
    ConcreteCategory.congr_hom (NatTrans.congr_app i.inv_hom_id _) v
  have hgood : ∀ y, SSet.π₀.mk y ∈ S → ∃ Z, θ.hom.app _ Z = y ∧ IsGoodPairing hC Z :=
      fun y hy => by
    have e := cancel θ y
    refine ⟨_, e, (mem_goodClasses hC _).1 ((hθ _).2 ?_)⟩
    rwa [SSet.mapπ₀_mk, e]
  have hSD : ∀ y, SSet.π₀.mk y ∈ S → SSet.π₀.mk (P.app (op ⦋0⦌) y) ∈ D' := fun y hy => by
    obtain ⟨Z, rfl, hZ, -⟩ := hgood y hy
    rw [evalAt_positive] at hZ
    change SSet.mapπ₀ κ _ ∈ D
    rw [SSet.mapπ₀_mk]
    exact (mem_dualizableClasses hC.1 _).2 hZ
  -- the maps
  let a : (componentsSubcomplex _ (goodClasses hC) : SSet.{0}) ⟶
      (componentsSubcomplex _ S : SSet.{0}) :=
    componentsLift S ((componentsSubcomplex _ (goodClasses hC)).ι ≫ θ.hom) fun x => by
      rw [NatTrans.comp_app, ConcreteCategory.comp_apply, ← SSet.mapπ₀_mk]
      exact (hθ _).1 (Canon.π₀_mk_mem_of_componentsSubcomplex _ x)
  let ψ : (componentsSubcomplex _ S : SSet.{0}) ⟶ (componentsSubcomplex _ D' : SSet.{0}) :=
    componentsLift D' ((componentsSubcomplex _ S).ι ≫ P) fun x =>
      hSD _ (Canon.π₀_mk_mem_of_componentsSubcomplex S x)
  let b : (componentsSubcomplex _ D' : SSet.{0}) ⟶ (componentsSubcomplex _ D : SSet.{0}) :=
    componentsLift D ((componentsSubcomplex _ D').ι ≫ κ) fun x => by
      rw [NatTrans.comp_app, ConcreteCategory.comp_apply, ← SSet.mapπ₀_mk]
      exact Canon.π₀_mk_mem_of_componentsSubcomplex D' x
  have ha : Canon.IsWeakEquivalence a :=
    Canon.isWeakEquivalence_componentsLift (hiso θ) hθ rfl
  have hb : Canon.IsWeakEquivalence b :=
    Canon.isWeakEquivalence_componentsLift hκ (fun _ => Iff.rfl) rfl
  have hκD : ∀ z, SSet.π₀.mk z ∈ D' → IsDualizable hC.1 (κ.app (op ⦋0⦌) z) := fun z hz => by
    exact (mem_dualizableClasses hC.1 _).1 (Eq.mp (congrArg (· ∈ D) (SSet.mapπ₀_mk κ z)) hz)
  have hψ : Canon.IsWeakEquivalence ψ := by
    refine isWeakEquivalence_components_positive (isInjectivelyFibrant_model hT) hA
      (fun y hy => ?_) (fun z hz => ?_) (fun z hz => ?_) ψ rfl
    · obtain ⟨Z, rfl, -, hZ⟩ := hgood y hy
      exact hZ
    · exact (nonempty_hasRightDual_hoSymmMonoidal_iff hA.1 (π₀_mk_unit_counit U (Index.mk 1 0) _)).1
        (isDualizable_objMap hC.1 hA.1 (modelUnit C) (hκD z hz))
    · obtain ⟨Z, hZ, hZz⟩ := exists_isGoodPairing_over hC (hκD z hz)
      exact ⟨_, ⟨Z, rfl, hZ⟩, hZz⟩
  -- assembly
  have e₁ := goodPairings_eq_componentsSubcomplex hC
  have e₂ := dualizableCore_eq_componentsSubcomplex hC
  refine ⟨(SSet.Subcomplex.eqToIso e₁).hom ≫ a ≫ ψ ≫ b ≫ (SSet.Subcomplex.eqToIso e₂).inv, ?_,
    (Bridge.isWeakEquivalence_iff _).1 ((hiso _).comp
      (ha.comp (hψ.comp (hb.comp (hiso (SSet.Subcomplex.eqToIso e₂).symm)))))⟩
  rw [evalAt_positive]
  rfl

end CobordismLow.DimensionOne
