import Canon.Lemmas.CobordismProgram.StableGluing.Basic

/-!
# Loops that die or come from the source after suspensions

A map of spectra that is bijective on stable homotopy groups kills only loops that die after
suspensions, and every loop of the target becomes homotopic, after suspensions, to the image of
a loop of the source.

## Main results

* `CobordismProgram.StableGluing.nullStably_of_weakEquivalence`
* `CobordismProgram.StableGluing.liftsLoop_of_weakEquivalence`
-/

universe u

open CategoryTheory Set SequentialSpectrum
open scoped unitInterval Topology

noncomputable section

namespace CobordismProgram.StableGluing

variable {X Y : SequentialSpectrum.{u}}

/-- A loop is stably null if an iterated suspension of it is homotopic to the constant loop. -/
inductive NullStably : ∀ (k m : ℕ), GenLoop (Fin m) (X.space k) (X.base k) → Prop
  | null {k m : ℕ} {p : GenLoop (Fin m) (X.space k) (X.base k)}
      (h : GenLoop.Homotopic p GenLoop.const) : NullStably k m p
  | suspended {k m : ℕ} {p : GenLoop (Fin m) (X.space k) (X.base k)}
      (h : NullStably (k + 1) (m + 1) (X.suspendLoop k m p)) : NullStably k m p

variable (f : X ⟶ Y)

/-- A loop of the target lifts stably if an iterated suspension of it is homotopic to the image of
a loop of the source. -/
inductive LiftsLoop : ∀ (k m : ℕ), GenLoop (Fin m) (Y.space k) (Y.base k) → Prop
  | lifted {k m : ℕ} {h : GenLoop (Fin m) (Y.space k) (Y.base k)}
      (q : GenLoop (Fin m) (X.space k) (X.base k))
      (hq : GenLoop.Homotopic (Hom.mapLoop f k q) h) : LiftsLoop k m h
  | suspended {k m : ℕ} {h : GenLoop (Fin m) (Y.space k) (Y.base k)}
      (hh : LiftsLoop (k + 1) (m + 1) (Y.suspendLoop k m h)) : LiftsLoop k m h

/-- The class of a suspended loop in the next stage. -/
theorem bonding_succ_mk (E : SequentialSpectrum.{u}) (a b j : ℕ)
    (p : GenLoop (Fin (a + 2 + j)) (E.space (b + j)) (E.base (b + j))) :
    E.bonding a b j (j + 1) (Nat.le_succ j) ⟦p⟧ =
      ⟦E.suspendLoop (b + j) (a + 2 + j) p⟧ :=
  (E.bonding_succ a b le_rfl _).trans
    (congrArg (E.suspensionHom (b + j) (a + 2 + j)) (E.bonding_self a b j _))

/-- A loop that becomes trivial at a later stage is stably null. -/
theorem nullStably_of_bonding (a b : ℕ) {j i : ℕ} (h : j ≤ i) :
    ∀ p : GenLoop (Fin (a + 2 + j)) (X.space (b + j)) (X.base (b + j)),
      X.bonding a b j i h ⟦p⟧ = 1 → NullStably (b + j) (a + 2 + j) p := by
  induction h using Nat.decreasingInduction with
  | self =>
    intro p hp
    exact .null (Quotient.exact ((X.bonding_self a b i _).symm.trans hp))
  | of_succ j hj ih =>
    intro p hp
    refine .suspended (ih _ ?_)
    rw [← bonding_succ_mk]
    exact (DirectedSystem.map_map' (f := fun i j h => X.bonding a b i j h) (Nat.le_succ j)
        hj _).trans hp

/-- A loop whose class at a later stage is an image lifts stably. -/
theorem liftsLoop_of_bonding (a b : ℕ) {j i : ℕ} (h : j ≤ i) (x : X.Stage a b i) :
    ∀ p : GenLoop (Fin (a + 2 + j)) (Y.space (b + j)) (Y.base (b + j)),
      Y.bonding a b j i h ⟦p⟧ = Hom.mapHomotopyGroup f (b + i) (a + 2 + i) x →
        LiftsLoop f (b + j) (a + 2 + j) p := by
  induction h using Nat.decreasingInduction with
  | self =>
    intro p hp
    induction x using Quotient.inductionOn with
    | _ q => exact .lifted q (Quotient.exact ((Y.bonding_self a b i _).symm.trans hp).symm)
  | of_succ j hj ih =>
    intro p hp
    refine .suspended (ih _ ?_)
    rw [← bonding_succ_mk]
    exact (DirectedSystem.map_map' (f := fun i j h => Y.bonding a b i j h) (Nat.le_succ j)
        hj _).trans hp

/-- Two elements of stages with one class become equal at a later stage. -/
theorem exists_bonding_eq (E : SequentialSpectrum.{u}) (n : ℤ) {i j : ℕ}
    (x : E.Stage n.toNat ((-n).toNat + 2) i) (y : E.Stage n.toNat ((-n).toNat + 2) j)
    (h : E.homotopyGroupOf n i x = E.homotopyGroupOf n j y) :
    ∃ l, ∃ hi : i ≤ l, ∃ hj : j ≤ l,
      E.bonding n.toNat ((-n).toNat + 2) i l hi x = E.bonding n.toNat ((-n).toNat + 2)
        j l hj y := by
  let a := n.toNat
  let b := (-n).toNat + 2
  have h1 : E.homotopyGroupOf n (max i j) (E.bonding a b i (max i j) (le_max_left i j) x *
      (E.bonding a b j (max i j) (le_max_right i j) y)⁻¹) = 1 := by
    rw [map_mul, map_inv, E.homotopyGroupOf_bonding, E.homotopyGroupOf_bonding, h,
      mul_inv_cancel]
  obtain ⟨l, hl, hl'⟩ := (E.homotopyGroupOf_eq_one_iff n _ _).1 h1
  rw [map_mul, map_inv, mul_inv_eq_one,
    DirectedSystem.map_map' (f := fun i j h => E.bonding a b i j h),
    DirectedSystem.map_map' (f := fun i j h => E.bonding a b i j h)] at hl'
  exact ⟨l, (le_max_left i j).trans hl, (le_max_right i j).trans hl, hl'⟩

/-- Loops killed by a weak equivalence of spectra are stably null. -/
theorem nullStably_of_weakEquivalence (hf : weakEquivalences f) (k m : ℕ)
    (p : GenLoop (Fin m) (X.space k) (X.base k))
    (hp : GenLoop.Homotopic (Hom.mapLoop f k p) GenLoop.const) : NullStably k m p := by
  suffices key : ∀ (n : ℤ) (k' m' j : ℕ) (p : GenLoop (Fin m') (X.space k') (X.base k')),
      k' = (-n).toNat + 2 + j → m' = n.toNat + 2 + j →
        GenLoop.Homotopic (Hom.mapLoop f k' p) GenLoop.const → NullStably k' m' p by
    refine .suspended (.suspended (key ((m : ℤ) - k) _ _ (min k m) _ (by omega) (by omega) ?_))
    rw [Hom.mapLoop_suspendLoop, Hom.mapLoop_suspendLoop]
    refine (Y.suspendLoop_homotopic _ _ (Y.suspendLoop_homotopic _ _ hp)).trans ?_
    rw [Y.suspendLoop_const, Y.suspendLoop_const]
  intro n k' m' j p hk hm hp
  subst hk hm
  have h1 : Hom.homotopyGroupMap f n (X.homotopyGroupOf n j ⟦p⟧) = 1 := by
    exact (Hom.homotopyGroupMap_of f n j _).trans ((congrArg (Y.homotopyGroupOf n j)
      (Quotient.sound hp : _ = (1 : Y.Stage _ _ j))).trans (map_one _))
  have h2 : X.homotopyGroupOf n j ⟦p⟧ = 1 := (hf n).1 (h1.trans (map_one _).symm)
  obtain ⟨l, hl, h3⟩ := (X.homotopyGroupOf_eq_one_iff n _ _).1 h2
  exact nullStably_of_bonding _ _ hl p h3

/-- Loops of the target of a weak equivalence of spectra lift stably. -/
theorem liftsLoop_of_weakEquivalence (hf : weakEquivalences f) (k m : ℕ)
    (h : GenLoop (Fin m) (Y.space k) (Y.base k)) : LiftsLoop f k m h := by
  suffices key : ∀ (n : ℤ) (k' m' j : ℕ) (h : GenLoop (Fin m') (Y.space k') (Y.base k')),
      k' = (-n).toNat + 2 + j → m' = n.toNat + 2 + j → LiftsLoop f k' m' h by
    exact .suspended (.suspended (key ((m : ℤ) - k) _ _ (min k m) _ (by omega) (by omega)))
  intro n k' m' j h hk hm
  subst hk hm
  obtain ⟨x, hx⟩ := (hf n).2 (Y.homotopyGroupOf n j ⟦h⟧)
  obtain ⟨i, x, rfl⟩ := X.homotopyGroupOf_surjective n x
  rw [Hom.homotopyGroupMap_of] at hx
  obtain ⟨l, hi, hj, hl⟩ := exists_bonding_eq Y n _ _ hx
  refine liftsLoop_of_bonding f _ _ hj (X.bonding _ _ i l hi x) h ?_
  rw [Hom.mapHomotopyGroup_bonding]
  exact hl.symm

end CobordismProgram.StableGluing
