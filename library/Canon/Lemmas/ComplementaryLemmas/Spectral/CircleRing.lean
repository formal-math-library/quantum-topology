import Canon.AlgebraicGeometry.Spectral.ZariskiSpectrum
import Canon.Lemmas.FundamentalGroup.Circle
import Mathlib.Topology.Instances.TrivSqZeroExt

/-!
# A ring space with a fundamental group

The pairs `(m, x)` of an integer and an element of the circle group `ℝ / ℤ` are a topological
commutative ring, in which the circle has square zero: `(m, x) (n, y) = (m n, m y + n x)`. Its path
components are the circles `{m} × ℝ / ℤ`. As an `E∞` ring space it has `π₀ = ℤ`, and its fundamental
group at zero is that of the circle, so it is not discrete.

## Main definitions and results

* `ComplementaryLemmas.Spectral.CircleRing`: the topological ring.
* `ComplementaryLemmas.Spectral.CircleRing.pi0Ring`: the path components are the integers.
* `ComplementaryLemmas.Spectral.CircleRing.nontrivial_pi_one`: the fundamental group is not trivial.
* `ComplementaryLemmas.Spectral.pi0RingOfTopologicalRing`: the ring `π₀` of a topological ring.
-/

universe u

open scoped unitInterval Topology Topology.Homotopy

namespace ComplementaryLemmas.Spectral

/-- If `f : R → S` is a surjective homomorphism of rings whose fibres are the path components of the
topological ring `R`, then `S` is the ring `π₀` of the ring space `R`. -/
noncomputable def pi0RingOfTopologicalRing (P : Operad.EInfinityPair.{u}) {R S : Type u}
    [CommRing R] [TopologicalSpace R] [IsTopologicalRing R] [CommRing S] (f : R →+* S)
    (hf : Function.Surjective f) (h : ∀ a b, f a = f b ↔ Joined a b) :
    (EInfinityRingSpace.ofTopologicalRing P R).Pi0Ring :=
  let e : ZerothHomotopy R ≃ S := Equiv.ofBijective
    (ZerothHomotopy.lift f fun a b p => (h a b).2 ⟨p⟩)
    ⟨fun x y => by
      induction x with | mk a => ?_
      induction y with | mk b => ?_
      exact fun e => Quotient.sound ((h a b).1 e),
    fun s => (hf s).imp' .mk fun _ => id⟩
  have he (a : R) : e.symm (f a) = .mk a := e.symm_apply_eq.2 rfl
  { ring := .of S
    equiv := e.symm
    map_add := fun x y => by
      obtain ⟨a, rfl⟩ := hf x
      obtain ⟨b, rfl⟩ := hf y
      refine (congrArg e.symm (map_add f a b).symm).trans ((he _).trans (Eq.trans ?_
        (congrArg₂ (EInfinityRingSpace.ofTopologicalRing P R).pi0Add (he a) (he b)).symm))
      exact congrArg ZerothHomotopy.mk (Fin.sum_univ_two ![a, b]).symm
    map_mul := fun x y => by
      obtain ⟨a, rfl⟩ := hf x
      obtain ⟨b, rfl⟩ := hf y
      refine (congrArg e.symm (map_mul f a b).symm).trans ((he _).trans (Eq.trans ?_
        (congrArg₂ (EInfinityRingSpace.ofTopologicalRing P R).pi0Mul (he a) (he b)).symm))
      exact congrArg ZerothHomotopy.mk (Fin.prod_univ_two ![a, b]).symm }

/-- The pairs of an integer and an element of the circle group `ℝ / ℤ`. -/
def CircleRing : Type u := ULift.{u} (TrivSqZeroExt ℤ (AddCircle (1 : ℝ)))

namespace CircleRing

noncomputable instance : CommRing CircleRing.{u} :=
  letI : Module ℤᵐᵒᵖ (AddCircle (1 : ℝ)) := Module.compHom _ ((RingHom.id ℤ).fromOpposite mul_comm)
  haveI : IsCentralScalar ℤ (AddCircle (1 : ℝ)) := ⟨fun _ _ => rfl⟩
  inferInstanceAs (CommRing (ULift.{u} (TrivSqZeroExt ℤ (AddCircle (1 : ℝ)))))

instance : TopologicalSpace CircleRing.{u} :=
  inferInstanceAs (TopologicalSpace (ULift.{u} (TrivSqZeroExt ℤ (AddCircle (1 : ℝ)))))

instance : IsTopologicalRing CircleRing.{u} :=
  letI : Module ℤᵐᵒᵖ (AddCircle (1 : ℝ)) := Module.compHom _ ((RingHom.id ℤ).fromOpposite mul_comm)
  haveI : IsCentralScalar ℤ (AddCircle (1 : ℝ)) := ⟨fun _ _ => rfl⟩
  haveI : ContinuousSMul ℤᵐᵒᵖ (AddCircle (1 : ℝ)) :=
    ⟨(continuous_smul (M := ℤ) (X := AddCircle (1 : ℝ))).comp
      ((MulOpposite.continuous_unop.comp continuous_fst).prodMk continuous_snd)⟩
  inferInstanceAs (IsTopologicalRing (ULift.{u} (TrivSqZeroExt ℤ (AddCircle (1 : ℝ)))))

/-- The integer of a pair. -/
def toInt : CircleRing.{u} →+* ULift.{u} ℤ where
  toFun a := ⟨a.down.fst⟩
  map_one' := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

/-- The element of the circle of a pair. -/
def toCircle : C(CircleRing.{u}, AddCircle (1 : ℝ)) :=
  ⟨fun a => a.down.snd, TrivSqZeroExt.continuous_snd.comp continuous_uliftDown⟩

/-- The pair of an integer and an element of the circle. -/
def ofCircle (m : ℤ) : C(AddCircle (1 : ℝ), CircleRing.{u}) :=
  ⟨fun x => ⟨(m, x)⟩, continuous_uliftUp.comp (continuous_const.prodMk continuous_id)⟩

/-- The path components are the circles. -/
theorem toInt_eq_iff (a b : CircleRing.{u}) : toInt a = toInt b ↔ Joined a b := by
  obtain ⟨m, x⟩ := a
  obtain ⟨n, y⟩ := b
  refine ⟨fun h => ?_, fun ⟨p⟩ => ?_⟩
  · obtain rfl : m = n := congrArg ULift.down h
    exact (PathConnectedSpace.joined x y).map (ofCircle m).continuous
  · have h := PreconnectedSpace.constant inferInstance
      (TrivSqZeroExt.continuous_fst.comp (continuous_uliftDown.comp p.continuous))
      (x := (0 : I)) (y := 1)
    exact (congrArg toInt p.source).symm.trans
      ((congrArg ULift.up h).trans (congrArg toInt p.target))

/-- The path components are the integers. -/
noncomputable def pi0Ring (P : Operad.EInfinityPair.{u}) :
    (EInfinityRingSpace.ofTopologicalRing P CircleRing.{u}).Pi0Ring :=
  pi0RingOfTopologicalRing P toInt (fun m => ⟨ofCircle m.down 0, rfl⟩) toInt_eq_iff

/-- The fundamental group at zero is not trivial. -/
theorem nontrivial_pi_one : Nontrivial (π_ 1 CircleRing.{u} 0) := by
  have h : Function.Injective (FundamentalGroup.map (ofCircle.{u} 0) 0) :=
    Function.LeftInverse.injective (g := FundamentalGroup.map toCircle.{u} (ofCircle.{u} 0 0))
      fun p => by
        induction p using Quotient.inductionOn with | h p => ?_
        rfl
  have : Nontrivial (FundamentalGroup (AddCircle (1 : ℝ)) 0) :=
    (AddCircle.fundamentalGroupEquiv 1 0).toEquiv.nontrivial
  have : Nontrivial (FundamentalGroup CircleRing.{u} 0) := h.nontrivial
  exact (HomotopyGroup.pi1EquivFundamentalGroup (X := CircleRing.{u}) (x := 0)).nontrivial

end CircleRing

end ComplementaryLemmas.Spectral
