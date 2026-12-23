import Canon.CobordismProgram.SphereGamma.Proofs.Grouplike
import Canon.CobordismProgram.InfiniteLoop.Proofs.Functoriality
import Canon.Lemmas.CobordismProgram.StableGluing.Loops

/-!
# Connectivity of the infinite loop spaces of a shift

If the homotopy of a spectrum in degree `-n` vanishes, its infinite loop space shifted by `n` is
connected: a loop representing a vertex becomes null after suspensions.

## Main results

* `CobordismProgram.subsingleton_π₀_infiniteLoop_shift`: the shifted infinite loop space is
  connected.
-/

open CategoryTheory Limits Simplicial Opposite SequentialSpectrum
open CobordismProgram.StableGluing CobordismProgram.SphereGamma
open scoped unitInterval Topology

noncomputable section

namespace CobordismProgram

variable (E : SequentialSpectrum.{0})

/-- Every loop in a degree where the homotopy of the spectrum vanishes is stably null. -/
theorem nullStably_of_subsingleton (k m : ℕ) [Subsingleton (E.homotopyGroup ((m : ℤ) - k))]
    (p : GenLoop (Fin m) (E.space k) (E.base k)) : NullStably k m p := by
  suffices key : ∀ (n : ℤ) (k' m' j : ℕ) (p : GenLoop (Fin m') (E.space k') (E.base k')),
      k' = (-n).toNat + 2 + j → m' = n.toNat + 2 + j → Subsingleton (E.homotopyGroup n) →
        NullStably k' m' p by
    exact .suspended (.suspended (key ((m : ℤ) - k) _ _ (min k m) _ (by omega) (by omega)
      inferInstance))
  intro n k' m' j p hk hm h
  subst hk hm
  obtain ⟨l, hl, h₁⟩ := (E.homotopyGroupOf_eq_one_iff n j ⟦p⟧).1 (Subsingleton.elim _ _)
  exact nullStably_of_bonding _ _ hl p h₁

/-- The vertex of a loop of a shift. -/
def shiftVertex (n m : ℕ) (p : GenLoop (Fin m) (E.space (n + m)) (E.base (n + m))) :
    (infiniteLoop.obj (spectrumShift E n)) _⦋0⦌ :=
  (colimit.ι (loopSystem (spectrumShift E n)) m).app (op ⦋0⦌) (TopCat.toSSetObj₀Equiv.symm p)

/-- A suspended loop has the same vertex. -/
theorem shiftVertex_suspend (n m : ℕ) (p : GenLoop (Fin m) (E.space (n + m)) (E.base (n + m))) :
    shiftVertex E n (m + 1) (E.suspendLoop (n + m) m p) = shiftVertex E n m p := by
  refine Eq.symm ((ConcreteCategory.congr_hom (congrArg
    (fun g : (loopSystem (spectrumShift E n)).obj m ⟶ infiniteLoop.obj (spectrumShift E n) =>
      g.app (op ⦋0⦌)) (colimit.w (loopSystem (spectrumShift E n)) (homOfLE m.le_succ)).symm)
    (TopCat.toSSetObj₀Equiv.symm p)).trans ?_)
  simp only [loopSystem, Functor.ofSequence_map_homOfLE_succ]
  rfl

/-- A homotopy of loops joins their vertices. -/
theorem π₀_mk_shiftVertex_eq (n m : ℕ)
    {p q : GenLoop (Fin m) (E.space (n + m)) (E.base (n + m))} (h : GenLoop.Homotopic p q) :
    SSet.π₀.mk (shiftVertex E n m p) = SSet.π₀.mk (shiftVertex E n m q) := by
  obtain ⟨H⟩ := h
  let c : C(I, loopStage (spectrumShift E n) m) :=
    ⟨fun t => ⟨H.toContinuousMap.curry t, fun y hy => (H.eq_fst t hy).trans (p.2 y hy)⟩,
      Continuous.subtype_mk H.toContinuousMap.curry.continuous _⟩
  exact SSet.π₀.sound (edgeOfPath (F := spectrumShift E n) c
    (GenLoop.ext _ _ fun y => ContinuousMap.HomotopyWith.apply_zero H y)
    (GenLoop.ext _ _ fun y => ContinuousMap.HomotopyWith.apply_one H y))

/-- A stably null loop has the class of the base vertex. -/
theorem π₀_mk_shiftVertex_of_nullStably (n : ℕ) {k m : ℕ}
    {p : GenLoop (Fin m) (E.space k) (E.base k)} (hp : NullStably k m p) :
    ∀ h : k = n + m, SSet.π₀.mk (shiftVertex E n m (h ▸ p)) =
      SSet.π₀.mk (shiftVertex E n 0 GenLoop.const) := by
  induction hp with
  | @null k m p hp =>
    rintro rfl
    refine (π₀_mk_shiftVertex_eq E n m hp).trans (congrArg _ ?_)
    clear p hp
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [← ih, ← shiftVertex_suspend E n m, suspendLoop_const]
  | @suspended k m p hp ih =>
    rintro rfl
    rw [← shiftVertex_suspend E n m]
    exact ih rfl

/-- Vanishing homotopy in degree `-n` makes the infinite loop space shifted by `n` connected. -/
theorem subsingleton_π₀_infiniteLoop_shift (n : ℕ)
    [Subsingleton (E.homotopyGroup (-(n : ℤ)))] :
    Subsingleton (SSet.π₀ (infiniteLoop.obj (spectrumShift E n))) := by
  refine subsingleton_of_forall_eq (SSet.π₀.mk (shiftVertex E n 0 GenLoop.const)) fun c => ?_
  obtain ⟨x, rfl⟩ := SSet.π₀.mk_surjective c
  obtain ⟨m, x, rfl⟩ := exists_eq_ι_infiniteLoop x
  obtain ⟨p, rfl⟩ := TopCat.toSSetObj₀Equiv.symm.surjective x
  have : Subsingleton (E.homotopyGroup ((m : ℤ) - ((n + m : ℕ) : ℤ))) := by
    rw [show (m : ℤ) - ((n + m : ℕ) : ℤ) = -(n : ℤ) by omega]
    infer_instance
  exact π₀_mk_shiftVertex_of_nullStably E n (nullStably_of_subsingleton E (n + m) m p) rfl

end CobordismProgram
