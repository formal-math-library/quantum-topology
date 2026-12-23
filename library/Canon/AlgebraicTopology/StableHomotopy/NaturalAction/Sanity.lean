import Canon.AlgebraicTopology.StableHomotopy.NaturalAction
import Canon.AlgebraicTopology.StableHomotopy.SignTwist.Sanity
import Canon.Lemmas.StableHomotopy.SignTwistSphere

/-!
# Tests for the natural actions of `ℤ/2` on spectra

The action of `V = k δ` is the twist by `δ` applied `k` times, or by `γ` applied `-k` times, so
that `δ` gives `X^δ`, `γ` gives `X^γ` and `0` the trivial action. For every `V` the functor is a
section of the forgetful functor up to a natural weak equivalence, it takes weak equivalences to
Borel weak equivalences, and the generator acts on the homotopy groups by `(-1)^k`. The actions of
`γ` and `δ` on the sphere spectrum are not trivial and differ, and they cancel one another.
-/

noncomputable section

namespace GSpectrum

open CategoryTheory

open FDRep.GrothendieckRing FDRep.realRepresentationRing

variable (V : FDRep.realRepresentationRing (Multiplicative (ZMod 2)))
  (hV : traceHom 1 (V : FDRep.GrothendieckRing (Multiplicative (ZMod 2))) = 0)

/-- The coefficient `k` of `V` satisfies `V = k δ`. -/
theorem eq_deltaCoefficient_zsmul : V = deltaCoefficient V hV • gammaDelta.2 :=
  (existsUnique_eq_zsmul_delta V hV).exists.choose_spec

/-- The action of `V` does not depend on a choice: it is that of the one `k` with `V = k δ`. -/
theorem naturalAction_eq_deltaMultiple (k : ℤ) (h : V = k • gammaDelta.2) :
    naturalAction V hV = deltaMultiple k := by
  rw [naturalAction, (existsUnique_eq_zsmul_delta V hV).unique (eq_deltaCoefficient_zsmul V hV) h]

/-- The action of `δ = σ - 1` on `X` is the twist `X^δ`. -/
theorem naturalAction_delta :
    naturalAction gammaDelta.2 traceHom_one_delta = trivial ℤˣ ⋙ deltaTwistFunctor :=
  naturalAction_eq_deltaMultiple _ _ 1 (one_smul ℤ _).symm

/-- On objects: `S^δ ∧ X` is `deltaTwist` of `X` with the trivial action. -/
theorem naturalAction_delta_obj (X : SequentialSpectrum.{0}) :
    (naturalAction gammaDelta.2 traceHom_one_delta).obj X = ((trivial ℤˣ).obj X).deltaTwist := by
  rw [naturalAction_delta]
  rfl

/-- The action of `γ = 1 - σ` on `X` is the twist `X^γ`. -/
theorem naturalAction_gamma :
    naturalAction gammaDelta.1 traceHom_one_gamma = trivial ℤˣ ⋙ gammaTwistFunctor :=
  naturalAction_eq_deltaMultiple _ _ (-1) ((neg_sub _ _).symm.trans (neg_one_zsmul _).symm)

/-- On objects: `S^γ ∧ X` is `gammaTwist` of `X` with the trivial action. -/
theorem naturalAction_gamma_obj (X : SequentialSpectrum.{0}) :
    (naturalAction gammaDelta.1 traceHom_one_gamma).obj X =
      ((trivial ℤˣ).obj X).gammaTwist := by
  rw [naturalAction_gamma]
  rfl

/-- The zero representation gives the trivial action. -/
theorem naturalAction_zero
    (h : traceHom 1 ((0 : FDRep.realRepresentationRing (Multiplicative (ZMod 2))) : FDRep.GrothendieckRing (Multiplicative (ZMod 2))) = 0) :
    naturalAction 0 h = trivial ℤˣ :=
  naturalAction_eq_deltaMultiple _ _ 0 (zero_smul ℤ _).symm

/-- The class of the trivial line is not allowed: its virtual dimension is `1`. -/
theorem traceHom_one_one_ne :
    traceHom 1 ((1 : FDRep.realRepresentationRing (Multiplicative (ZMod 2))) : FDRep.GrothendieckRing (Multiplicative (ZMod 2))) ≠ 0 := by
  rw [OneMemClass.coe_one, map_one]
  exact one_ne_zero

/-- Repeated twists receive the spectrum itself by a natural weak equivalence. -/
theorem exists_unit_iterateFromTrivial (T : GSpectrum.{0} ℤˣ ⥤ GSpectrum.{0} ℤˣ)
    (η : forget ℤˣ ⟶ T ⋙ forget ℤˣ)
    (hη : ∀ X, SequentialSpectrum.weakEquivalences (η.app X)) (n : ℕ) :
    ∃ ε : 𝟭 _ ⟶ iterateFromTrivial T n ⋙ forget ℤˣ,
      ∀ X, SequentialSpectrum.weakEquivalences (ε.app X) := by
  induction n with
  | zero =>
    exact ⟨⟨fun X => 𝟙 X, fun _ _ _ => rfl⟩, fun X =>
      SequentialSpectrum.weakEquivalences.id_mem _⟩
  | succ n ih =>
    obtain ⟨ε, hε⟩ := ih
    exact ⟨ε ≫ Functor.whiskerLeft (iterateFromTrivial T n) η, fun X =>
      SequentialSpectrum.weakEquivalences.comp_mem _ _ (hε X) (hη _)⟩

/-- The map `X → Ω (X ∧ S¹)` to the twist by `δ` is natural in the `ℤ/2`-spectrum. -/
def deltaUnit : forget ℤˣ ⟶ deltaTwistFunctor ⋙ forget ℤˣ where
  app X := X.toSequentialSpectrum.loopUnit
  naturality _ _ j := SequentialSpectrum.loopUnit_naturality j.hom

/-- The map `X → Ω (X ∧ S¹)` to the twist by `γ` is natural in the `ℤ/2`-spectrum. -/
def gammaUnit : forget ℤˣ ⟶ gammaTwistFunctor ⋙ forget ℤˣ where
  app X := X.toSequentialSpectrum.loopUnit
  naturality _ _ j := SequentialSpectrum.loopUnit_naturality j.hom

/-- A section of the forgetful functor: `X → S^V ∧ X` is a weak equivalence of the underlying
spectra, natural in `X`. -/
theorem exists_unit_naturalAction :
    ∃ η : 𝟭 _ ⟶ naturalAction V hV ⋙ forget ℤˣ,
      ∀ X, SequentialSpectrum.weakEquivalences (η.app X) := by
  unfold naturalAction
  rcases deltaCoefficient V hV with n | n
  · exact exists_unit_iterateFromTrivial _ deltaUnit
      (fun X => SequentialSpectrum.weakEquivalences_loopUnit X.toSequentialSpectrum) n
  · exact exists_unit_iterateFromTrivial _ gammaUnit
      (fun X => SequentialSpectrum.weakEquivalences_loopUnit X.toSequentialSpectrum) (n + 1)

/-- The action respects weak equivalences, so it passes to homotopy categories. -/
theorem borelWeakEquivalences_naturalAction_map {X Y : SequentialSpectrum.{0}} (f : X ⟶ Y)
    (hf : SequentialSpectrum.weakEquivalences f) :
    borelWeakEquivalences ℤˣ ((naturalAction V hV).map f) := by
  obtain ⟨η, hη⟩ := exists_unit_naturalAction V hV
  refine SequentialSpectrum.weakEquivalences.of_precomp _ _ (hη X) ?_
  have h := η.naturality f
  exact h ▸ SequentialSpectrum.weakEquivalences.comp_mem _ _ hf (hη Y)

/-- Each twist changes the sign of the generator on homotopy groups. -/
theorem homotopyGroupMap_actHom_iterate (T : GSpectrum.{0} ℤˣ ⥤ GSpectrum.{0} ℤˣ)
    (u : ∀ X : GSpectrum.{0} ℤˣ, X.toSequentialSpectrum ⟶ (T.obj X).toSequentialSpectrum)
    (hu : ∀ X, SequentialSpectrum.weakEquivalences (u X))
    (hT : ∀ (X : GSpectrum.{0} ℤˣ) (m : ℤ) (w : X.toSequentialSpectrum.homotopyGroup m),
      SequentialSpectrum.Hom.homotopyGroupMap ((T.obj X).actHom (-1)) m
          (SequentialSpectrum.Hom.homotopyGroupMap (u X) m w) =
        (SequentialSpectrum.Hom.homotopyGroupMap (u X) m
          (SequentialSpectrum.Hom.homotopyGroupMap (X.actHom (-1)) m w))⁻¹)
    (n : ℕ) (X : SequentialSpectrum.{0}) (m : ℤ)
    (z : ((iterateFromTrivial T n).obj X).toSequentialSpectrum.homotopyGroup m) :
    SequentialSpectrum.Hom.homotopyGroupMap (((iterateFromTrivial T n).obj X).actHom (-1)) m z =
      z ^ ((-1 : ℤ) ^ n) := by
  induction n with
  | zero =>
    rw [pow_zero, zpow_one]
    exact SequentialSpectrum.Hom.homotopyGroupMap_id m z
  | succ n ih =>
    obtain ⟨w, rfl⟩ := (hu ((iterateFromTrivial T n).obj X) m).2 z
    refine (hT _ m w).trans ?_
    rw [ih w, map_zpow, ← zpow_neg, pow_succ, mul_neg_one]
    rfl

/-- On homotopy groups the generator acts on `S^{kδ} ∧ X` by `z ↦ z^{(-1)^k}`: by the identity
for even `k` and by the inversion for odd `k`. -/
theorem homotopyGroupMap_actHom_naturalAction (k : ℤ) (h : V = k • gammaDelta.2)
    (X : SequentialSpectrum.{0}) (m : ℤ)
    (z : ((naturalAction V hV).obj X).toSequentialSpectrum.homotopyGroup m) :
    SequentialSpectrum.Hom.homotopyGroupMap (((naturalAction V hV).obj X).actHom (-1)) m z =
      z ^ ((-1 : ℤ) ^ k.natAbs) := by
  revert z
  rw [naturalAction_eq_deltaMultiple V hV k h]
  rcases k with n | n
  · exact homotopyGroupMap_actHom_iterate deltaTwistFunctor
      (fun Y => Y.toSequentialSpectrum.loopUnit)
      (fun Y => SequentialSpectrum.weakEquivalences_loopUnit Y.toSequentialSpectrum)
      (fun Y m w => homotopyGroupMap_actHom_deltaTwist Y m w) n X m
  · exact homotopyGroupMap_actHom_iterate gammaTwistFunctor
      (fun Y => Y.toSequentialSpectrum.loopUnit)
      (fun Y => SequentialSpectrum.weakEquivalences_loopUnit Y.toSequentialSpectrum)
      (fun Y m w => homotopyGroupMap_actHom_gammaTwist Y m w) (n + 1) X m

/-- Non-example: the action of `δ` on the sphere spectrum is not the trivial one. -/
theorem naturalAction_delta_sphere_act_ne :
    ∃ p : ((naturalAction gammaDelta.2 traceHom_one_delta).obj
        SequentialSpectrum.sphereSpectrum.{0}).space 0,
      ((naturalAction gammaDelta.2 traceHom_one_delta).obj
        SequentialSpectrum.sphereSpectrum.{0}).act 0 (-1) p ≠ p := by
  rw [naturalAction_delta_obj]
  exact deltaTwist_trivial_sphereSpectrum_act_ne

/-- The actions of `γ` and of `δ` are opposite and not equal: one after the other they cancel in
`ho Sh_{ℤ/2}`, while on the sphere spectrum they move a loop to different loops. -/
theorem nonempty_iso_gammaTwist_naturalAction_delta (X : SequentialSpectrum.{0}) :
    Nonempty ((toBorelHomotopyCategory ℤˣ).obj
        ((naturalAction gammaDelta.2 traceHom_one_delta).obj X).gammaTwist ≅
      (toBorelHomotopyCategory ℤˣ).obj ((trivial ℤˣ).obj X)) ∧
    deltaMultiple 1 ≠ deltaMultiple (-1) := by
  refine ⟨by rw [naturalAction_delta_obj]; exact nonempty_iso_gammaTwist_deltaTwist _, fun h => ?_⟩
  exact deltaTwist_sphereSpectrum_ne_gammaTwist (Functor.congr_obj h _)

end GSpectrum

end
