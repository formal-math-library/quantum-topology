/-
Tuples of holonomies and the classes of bundles that extend over a space.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Assembly.Pairing
import Canon.Lemmas.Covering.OrbitCount
import Canon.Lemmas.FiniteGauge.Classification
import Canon.Lemmas.FiniteGauge.CylinderModel
import Canon.Lemmas.FiniteGauge.RelativeBundle

/-!
# Classes from tuples of holonomies

Let `ι` map a path-connected space into one whose loops it generates, and let a family of loops
of the target be such that a homomorphism to `G` is an arbitrary tuple of values on them, as for
the cores of a handlebody.  A tuple then gives the class of the restriction of the bundle with
these holonomies; all classes that extend arise, each from `#G` times its mass many tuples.

## Main results

* `FusionFieldTheory.classMass_classPullback`: the mass of a restriction.
* `FusionFieldTheory.exists_tupleClasses`.
-/

open CategoryTheory FiniteGauge FiniteGauge.PrincipalBundleB Function

noncomputable section

namespace FusionFieldTheory

variable {G : Type} [Group G] {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

/-- The holonomy of a pull-back is the holonomy at the image of the loop, on all classes. -/
theorem holonomy_pullback_eq_comp (P : PrincipalBundleB G X) (f : C(Y, X)) (y : Y)
    (e : P.proj ⁻¹' {f y}) :
    (P.pullback f).holonomy (x := y) ⟨⟨(y, e), e.2.symm⟩, rfl⟩ =
      (P.holonomy e).comp (FundamentalGroup.map f y) := by
  refine MonoidHom.ext fun c => ?_
  induction c using Quotient.inductionOn with
  | _ γ => exact holonomy_pullback P f e e.2.symm γ

/-- Pulling back along the identity changes no class. -/
theorem classPullback_id (c : BundleClass G X) : classPullback (ContinuousMap.id X) c = c := by
  induction c using Quotient.inductionOn with
  | _ P => exact Quotient.sound ⟨(pullbackIdIso G X).app P⟩

variable [PathConnectedSpace X] [PathConnectedSpace Y] [LocallyPathConnectedSpace X]
  [LocallyPathConnectedSpace Y]

/-- Restriction to a space whose loops generate keeps the mass of a class. -/
theorem classMass_classPullback (ι : C(Y, X)) (y : Y)
    (hι : Surjective (FundamentalGroup.map ι y)) (c : BundleClass G X) :
    classMass (classPullback ι c) = classMass c := by
  induction c using Quotient.inductionOn with
  | _ P =>
    obtain ⟨e⟩ := P.nonempty_fiber (ι y)
    change 1 / (Nat.card (Aut (P.pullback ι)) : ℚ) = 1 / (Nat.card (Aut P) : ℚ)
    rw [card_aut (P.pullback ι) (x := y) ⟨⟨(y, e), e.2.symm⟩, rfl⟩,
      holonomy_pullback_eq_comp P ι y e, MonoidHom.coe_comp, hι.range_comp, P.card_aut e]

variable [Finite G]

/-- **Classes from tuples.** When the loops of `Y` generate those of `X` and homomorphisms from
the fundamental group of `X` to `G` are the tuples of their values on the loops `γ`, there is a
map from tuples to classes on `Y` that takes the holonomies of a bundle along `γ` to its
restriction; its range is the classes that extend, and such a class has `#G` times its mass many
tuples. -/
theorem exists_tupleClasses (K : Type*) [Field K] [CharZero K] (hX : SemilocallySimplyConnected X)
    (ι : C(Y, X)) (y : Y) (hι : Surjective (FundamentalGroup.map ι y)) {J : Type*}
    (γ : J → FundamentalGroup X (ι y))
    (hγ : Bijective fun (β : FundamentalGroup X (ι y) →* G) j => β (γ j)) :
    ∃ σ : (J → G) → BundleClass G Y,
      (∀ (Q : PrincipalBundleB G X) (e : Q.proj ⁻¹' {ι y}),
        σ (fun j => Q.holonomy e (γ j)) = classPullback ι (Quotient.mk _ Q)) ∧
      Set.range σ = Set.range (classPullback ι) ∧
      ∀ c ∈ Set.range σ,
        (Nat.card {x // σ x = c} : K) = (Nat.card G : K) * (classMass c : K) := by
  classical
  choose β hβ using hγ.2
  choose Q e hQ using fun x => exists_holonomy_eq hX (β x)
  -- the restriction remembers the holonomy up to conjugation
  have hinj : ∀ (P P' : PrincipalBundleB G X) (p : P.proj ⁻¹' {ι y}) (p' : P'.proj ⁻¹' {ι y}),
      classPullback ι (Quotient.mk _ P) = classPullback ι (Quotient.mk _ P') ↔
        ∃ g : G, ∀ c, P'.holonomy p' c = g * P.holonomy p c * g⁻¹ := by
    intro P P' p p'
    refine ⟨fun h => ?_,
      fun h => congrArg _ (Quotient.sound ((isIsomorphic_iff_conj P P' p p').2 h))⟩
    obtain ⟨g, hg⟩ := (isIsomorphic_iff_conj (P.pullback ι) (P'.pullback ι)
      (x := y) ⟨⟨(y, p), p.2.symm⟩, rfl⟩ ⟨⟨(y, p'), p'.2.symm⟩, rfl⟩).1 (Quotient.exact h)
    refine ⟨g, fun c => ?_⟩
    obtain ⟨d, rfl⟩ := hι c
    have h' := hg d
    rw [holonomy_pullback_eq_comp P ι y p, holonomy_pullback_eq_comp P' ι y p'] at h'
    exact h'
  let σ : (J → G) → BundleClass G Y := fun x => classPullback ι (Quotient.mk _ (Q x))
  have hσ : ∀ (P : PrincipalBundleB G X) (p : P.proj ⁻¹' {ι y}),
      σ (fun j => P.holonomy p (γ j)) = classPullback ι (Quotient.mk _ P) := by
    intro P p
    refine (hinj _ P (e _) p).2 ⟨1, fun c => ?_⟩
    have h : β (fun j => P.holonomy p (γ j)) = P.holonomy p := hγ.1 (hβ _)
    rw [hQ, h, one_mul, inv_one, mul_one]
  refine ⟨σ, hσ, Set.ext fun c => ⟨fun ⟨x, hx⟩ => ⟨_, hx⟩, fun ⟨d, hd⟩ => ?_⟩, ?_⟩
  · induction d using Quotient.inductionOn with
    | h P =>
      obtain ⟨p⟩ := P.nonempty_fiber (ι y)
      exact ⟨_, (hσ P p).trans hd⟩
  rintro c ⟨x, rfl⟩
  let _ := MonoidHom.conjMulAction (FundamentalGroup X (ι y)) G
  -- the tuples of a class are the orbit of a homomorphism
  have hfib : Nat.card {x' // σ x' = σ x} = Nat.card (MulAction.orbit G (β x)) := by
    refine (Nat.card_congr (Equiv.subtypeEquiv (Equiv.ofBijective _ hγ) fun δ => ?_)).symm
    rw [MonoidHom.mem_orbit_conjMulAction_iff, eq_comm (a := σ _)]
    change _ ↔ classPullback ι _ = classPullback ι _
    rw [hinj (Q x) (Q _) (e x) (e _), hQ, hQ]
    have h : β (fun j => δ (γ j)) = δ := hγ.1 (hβ _)
    simp only [Equiv.ofBijective_apply, h]
  -- its mass is the inverse order of the stabiliser
  have hmass : classMass (σ x) = 1 / (Nat.card (MulAction.stabilizer G (β x)) : ℚ) := by
    refine (classMass_classPullback ι y hι _).trans ?_
    change 1 / (Nat.card (Aut (Q x)) : ℚ) = _
    rw [card_aut (Q x) (e x), MonoidHom.stabilizer_conjMulAction, hQ]
  rw [hfib, hmass, Rat.cast_div, Rat.cast_one, Rat.cast_natCast, mul_one_div]
  have : Fintype G := Fintype.ofFinite G
  have hcard : Nat.card (MulAction.orbit G (β x)) * Nat.card (MulAction.stabilizer G (β x)) =
      Nat.card G := by
    rw [← Nat.card_prod, Nat.card_congr (MulAction.orbitProdStabilizerEquivGroup G (β x))]
  rw [eq_div_iff (Nat.cast_ne_zero.2 Nat.card_pos.ne'), ← Nat.cast_mul, hcard]

end FusionFieldTheory
