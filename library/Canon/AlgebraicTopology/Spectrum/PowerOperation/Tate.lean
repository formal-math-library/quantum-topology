import Canon.AlgebraicTopology.Spectrum.Tate.Diagonal
import Canon.AlgebraicTopology.Spectrum.Equivariant.GeometricFixedPoints
import Canon.AlgebraicTopology.Spectrum.Thom.Units
import Canon.AlgebraicTopology.Spectrum.EInfinityRing.PowerOperation
import Mathlib.AlgebraicTopology.SingularSet
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.RingTheory.AdicCompletion.Basic
import Mathlib.RingTheory.RingHom.Etale
import Mathlib.RingTheory.WittVector.Compare

universe u w

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonoidalClosed Simplicial
  OnePoint

namespace EInfinityRingSpace
variable {P : Operad.EInfinityPair.{u}} (A : EInfinityRingSpace P)

def zerothCohomology (Y : Type u) [TopologicalSpace Y] : Type u :=
  Quotient (⟨ContinuousMap.Homotopic, ContinuousMap.Homotopic.equivalence⟩ : Setoid C(Y, A.carrier))

variable (P) in
abbrev timesBSigma (p : ℕ) (Y : Type u) [TopologicalSpace Y] : Type u :=
  Quot fun a b : P.mul.ops p × Y => ∃ σ : Equiv.Perm (Fin p), P.mul.relabel σ a.1 = b.1 ∧ a.2 = b.2

def powerMap (p : ℕ) {Y : Type u} [TopologicalSpace Y] (f : C(Y, A.carrier)) :
    C(timesBSigma P p Y, A.carrier) where
  toFun := Quot.lift (fun a => A.mulAct.act a.1 fun _ => f a.2) (by
    rintro ⟨c, y⟩ ⟨_, _⟩ ⟨σ, rfl, rfl⟩
    exact (A.mulAct.act_relabel σ c fun _ => f y).symm)
  continuous_toFun := continuous_quot_lift _ ((A.mulAct.continuous_act p).comp
    (continuous_fst.prodMk (continuous_pi fun _ => f.continuous.comp continuous_snd)))

def powerOperation (p : ℕ) (Y : Type u) [TopologicalSpace Y] :
    A.zerothCohomology Y → A.zerothCohomology (timesBSigma P p Y) :=
  Quotient.map (A.powerMap p) fun _ _ ⟨F⟩ => ⟨{
    toFun := fun q => Quot.lift (fun a : P.mul.ops p × Y => A.mulAct.act a.1 fun _ => F (q.1, a.2))
      (by rintro ⟨c, y⟩ ⟨_, _⟩ ⟨σ, rfl, rfl⟩
          exact (A.mulAct.act_relabel σ c fun _ => F (q.1, y)).symm) q.2
    continuous_toFun := isQuotientMap_quot_mk.continuous_lift_prod_right
      ((A.mulAct.continuous_act p).comp ((continuous_fst.comp continuous_snd).prodMk
        (continuous_pi fun _ => F.continuous.comp (continuous_fst.prodMk
          (continuous_snd.comp continuous_snd)))))
    map_zero_left := Quot.ind fun _ => by
      simp only [ContinuousMap.Homotopy.apply_zero, powerMap, ContinuousMap.coe_mk]
    map_one_left := Quot.ind fun _ => by
      simp only [ContinuousMap.Homotopy.apply_one, powerMap, ContinuousMap.coe_mk] }⟩

noncomputable def padicToWitt (p : ℕ) [Fact p.Prime] (n : ℕ) :
    ℤ_[p] →+* WittVector p (GaloisField p n) :=
  (WittVector.map (algebraMap (ZMod p) _)).comp (WittVector.equiv p).symm.toRingHom

end EInfinityRingSpace

structure TransferData (S T : Type*) [CommRing S] [CommRing T] where
  restrict : T →+* S
  transfer : S →+ T
  transfer_mul_restrict : ∀ a b, transfer (a * restrict b) = transfer a * b

def TransferData.transferIdeal {S T : Type*} [CommRing S] [CommRing T] (τ : TransferData S T) :
    Ideal T where
  carrier := Set.range τ.transfer
  add_mem' := by rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩; exact ⟨a + b, map_add _ a b⟩
  zero_mem' := ⟨0, map_zero _⟩
  smul_mem' := by
    rintro c _ ⟨a, rfl⟩
    exact ⟨a * τ.restrict c, by rw [τ.transfer_mul_restrict, smul_eq_mul, mul_comm]⟩
