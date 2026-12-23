import Canon.Lemmas.ComplementaryLemmas.SymmetricPairing.IterMul
import Canon.Lemmas.ComplementaryLemmas.SymmetricPairing.Laws
import Canon.Lemmas.ComplementaryLemmas.SymmetricPairing.SmashOne

/-!
# The pairings with one factor and with none

The pairing of naive homotopy groups for one factor is the action of the injection monoid, and the
one without factors has the unit of a symmetric ring spectrum as its value.

## Main definitions

* `ComplementaryLemmas.degreeCast`: the identification of naive homotopy groups of equal degrees.
* `ComplementaryLemmas.ringOne`: the unit in the naive homotopy groups of a symmetric ring spectrum.
-/

open OnePoint SymmetricSpectrum SymmetricRingSpectrum

noncomputable section

universe u

namespace ComplementaryLemmas

variable {X : SymmetricSpectrum.{u}} {k l : ℤ}

variable (X) in
/-- The naive homotopy groups of equal degrees. -/
def degreeCast (h : k = l) : X.naiveHomotopyGroup k →+ X.naiveHomotopyGroup l :=
  h ▸ AddMonoidHom.id _

/-- Nothing changes in the same degree. -/
theorem degreeCast_self (h : k = k) (x : X.naiveHomotopyGroup k) : degreeCast X h x = x :=
  rfl

/-- A loop of degree `k`, as one of an equal degree. -/
def LoopRep.inDegree (h : k = l) (p : LoopRep X k) : LoopRep X l where
  level := p.level
  dim := p.dim
  dim_eq := h ▸ p.dim_eq
  loop := p.loop

/-- The class of a loop in an equal degree. -/
theorem cls_inDegree (h : k = l) (p : LoopRep X k) : (p.inDegree h).cls = degreeCast X h p.cls := by
  subst h
  rfl

/-- Injections act in the same way in equal degrees. -/
theorem injectionRep_degreeCast (h : k = l) (f : InjectionMonoid) (x : X.naiveHomotopyGroup k) :
    injectionRep X l f (degreeCast X h x) = degreeCast X h (injectionRep X k f x) := by
  subst h
  rfl

namespace Multimorphism

/-- **The pairing with one factor** is the action of the injection monoid. -/
theorem single_pairing (φ : ℕ × Fin 1 ↪ ℕ) {k : Fin 1 → ℤ} (x : ∀ i, X.naiveHomotopyGroup (k i))
    (f : InjectionMonoid) (hf : ∀ a, f.1 a = φ (a, 0)) :
    (single X).pairing φ k x =
      degreeCast X (Fin.sum_univ_one k).symm (injectionRep X (k 0) f (x 0)) := by
  obtain ⟨p, rfl⟩ := exists_cls_eq_family x
  have hf' (i) (a : Fin (p i).level) :
      f.1 (finSigmaFinEquiv (n := fun i => (p i).level) ⟨i, a⟩) = φ (a, i) := by
    obtain rfl := Subsingleton.elim 0 i
    refine (congrArg f.1 ?_).trans (hf a)
    exact RingPlaces.blocks_zero (d := fun i => (p i).level) rfl a
  have hp : (single X).mulRep p = (p 0).inDegree (Fin.sum_univ_one k).symm := by
    rw [← (single X).mulRep'_eq p (Fin.sum_univ_one _) (Fin.sum_univ_one _)]
    refine congrArg (fun q => ((p 0).inDegree (Fin.sum_univ_one k).symm).withLoop q)
      (GenLoop.ext _ _ fun t => congrArg (p 0).loop (funext fun a => congrArg t (Fin.ext ?_)))
    exact RingPlaces.blocks_zero (Fin.sum_univ_one fun i => (p i).dim) a
  have hs : (∑ i : Fin 1, ∑ j : Fin 1, if i < j then ((p i).level : ℤ) * k j else 0) = 0 := by
    simp
  rw [pairing_cls (single X) φ p f hf', hp, cls_inDegree, injectionRep_degreeCast, hs,
    Int.negOnePow_zero, Units.val_one, one_smul]

end Multimorphism

variable (R : SymmetricRingSpectrum.{u})

/-- The unit `ι₀(0) ∈ R₀` as a loop of dimension `0`. -/
def unitLoop : LoopRep (forgetToSpectrum.obj R) 0 where
  level := 0
  dim := 0
  dim_eq := rfl
  loop := ⟨ContinuousMap.const _ (R.ι₀ ((0 : Fin 0 → ℝ) : sphere 0)), fun _ ⟨i, _⟩ => i.elim0⟩

/-- **The unit** in the naive homotopy groups of a symmetric ring spectrum, the class of the unit
`ι₀(0) ∈ R₀` as a loop of dimension `0`. -/
def ringOne : (forgetToSpectrum.obj R).naiveHomotopyGroup 0 :=
  (unitLoop R).cls

/-- **The pairing without factors** is the unit. -/
theorem iterMul_zero_pairing (φ : ℕ × Fin 0 ↪ ℕ) (k : Fin 0 → ℤ)
    (x : ∀ i, (forgetToSpectrum.obj R).naiveHomotopyGroup (k i)) :
    (iterMulMultimorphism R 0).pairing φ k x =
      degreeCast _ (Fin.sum_univ_zero k).symm (ringOne R) := by
  obtain ⟨p, rfl⟩ := Multimorphism.exists_cls_eq_family x
  have hs : (∑ i : Fin 0, ∑ j, if i < j then ((p i).level : ℤ) * k j else 0) = 0 :=
    Fin.sum_univ_zero _
  rw [Multimorphism.pairing_cls _ φ p 1 fun i => i.elim0, map_one, Module.End.one_apply, hs,
    Int.negOnePow_zero, Units.val_one, one_smul, ringOne, ← cls_inDegree]
  exact congrArg (fun q => (((unitLoop R).inDegree (Fin.sum_univ_zero k).symm).withLoop q).cls)
    (GenLoop.ext _ _ fun _ => rfl)

end ComplementaryLemmas
