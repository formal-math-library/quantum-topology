import Canon.AlgebraicTopology.StableHomotopy.Spectrum
import Canon.Other.Proofs.StableHomotopy.HomotopyGroup

/-!
# The two parts of the library' categories of spectra

A sequential spectrum and a spectrum of `Canon.Other` are the same data: spaces with base points
and structure maps on `I × X_n`. This file gives the identification as a pair of inverse functors
and identifies the homotopy groups: the colimit of the groups `π_{n+k} (X_k)` along the suspension
homomorphisms is the quotient of all representatives by homotopy and suspension, with the
concatenation of loops.

## Main definitions

* `SequentialSpectrum.toOther`, `SequentialSpectrum.ofOther`: the functors between the categories,
  mutually inverse.
* `SequentialSpectrum.homotopyGroupEquivOther X n`: the isomorphism of the homotopy groups, natural
  in `X` by `SequentialSpectrum.homotopyGroupEquivOther_map`.
* `SequentialSpectrum.stableEquivalences_toOther_iff`: the weak equivalences correspond.
-/

noncomputable section

open CategoryTheory
open scoped unitInterval Topology

namespace SequentialSpectrum

open Canon.StableHomotopy (stableEquivalences)
open Canon.StableHomotopy.Spectrum (StableHomotopyGroup stageClass stableHomotopyMap Representative
  Step)

/-- A sequential spectrum read as a spectrum of the other part of the library: the same spaces, base points
and structure maps. -/
def toOther : SequentialSpectrum.{0} ⥤ Canon.StableHomotopy.Spectrum where
  obj X :=
    { space := fun n => TopCat.of (X.space n)
      base := X.base
      structureMap := X.structMap
      structureMap_collapse := fun n t x h => by
        rcases h with rfl | rfl | rfl
        exacts [X.structMap_zero n x, X.structMap_one n x, X.structMap_base n t] }
  map f :=
    { app := f.app
      map_base := f.app_base
      comm := f.app_structMap }

/-- A spectrum of the other part of the library read as a sequential spectrum. -/
def ofOther : Canon.StableHomotopy.Spectrum ⥤ SequentialSpectrum.{0} where
  obj E :=
    { space := fun n => E.space n
      base := E.base
      structMap := E.structureMap
      structMap_zero := fun n x => E.structureMap_collapse n 0 x (Or.inl rfl)
      structMap_one := fun n x => E.structureMap_collapse n 1 x (Or.inr (Or.inl rfl))
      structMap_base := fun n t => E.structureMap_collapse n t _ (Or.inr (Or.inr rfl)) }
  map φ :=
    { app := φ.app
      app_base := φ.map_base
      app_structMap := φ.comm }

variable (X : SequentialSpectrum.{0}) {Y : SequentialSpectrum.{0}} (n : ℤ)

/-- The degree of the loops of the `j`-th stage of `π_n`. -/
theorem stage_degree (j : ℕ) :
    ((n.toNat + 2 + j : ℕ) : ℤ) = ((-n).toNat + 2 + j : ℕ) + n := by
  omega

/-- The class in the other part of the library's stable homotopy group of an element of a stage of `π_n`. -/
def stageToOther (j : ℕ) (x : X.Stage n.toNat ((-n).toNat + 2) j) :
    (toOther.obj X).StableHomotopyGroup n :=
  stageClass (E := toOther.obj X) (stage_degree n j) x

/-- A suspended homotopy class has the same stable class. -/
theorem stageClass_suspensionHom {k m : ℕ} [Nonempty (Fin m)] (h : (m : ℤ) = k + n)
    (h' : ((m + 1 : ℕ) : ℤ) = (k + 1 : ℕ) + n)
    (x : HomotopyGroup (Fin m) (X.space k) (X.base k)) :
    stageClass (E := toOther.obj X) h' (X.suspensionHom k m x) =
      stageClass (E := toOther.obj X) h x := by
  induction x using Quotient.inductionOn with
  | _ f => exact (Quot.sound (Step.suspend (⟨k, m, h, f⟩ : (toOther.obj X).Representative n))).symm

/-- The class of a stage element is unchanged by the bonding maps. -/
theorem stageToOther_bonding {i j : ℕ} (h : i ≤ j)
    (x : X.Stage n.toNat ((-n).toNat + 2) i) :
    X.stageToOther n j (X.bonding n.toNat ((-n).toNat + 2) i j h x) = X.stageToOther n i x := by
  induction j, h using Nat.le_induction with
  | base => rw [bonding_self]
  | succ j h ih =>
    rw [bonding_succ _ _ _ h, ← ih]
    exact X.stageClass_suspensionHom n (stage_degree n j) _ _

/-- The map from the colimit to the other part of the library's stable homotopy group. -/
def homotopyGroupToOther : X.homotopyGroup n → (toOther.obj X).StableHomotopyGroup n :=
  DirectLimit.lift _ (X.stageToOther n) fun _ _ h x => (X.stageToOther_bonding n h x).symm

@[simp]
theorem homotopyGroupToOther_of (j : ℕ) (x : X.Stage n.toNat ((-n).toNat + 2) j) :
    X.homotopyGroupToOther n (X.homotopyGroupOf n j x) = X.stageToOther n j x := rfl

/-- The class of a product of homotopy classes of a stage of dimension at least two is the sum of
their classes. -/
theorem stageClass_mul_of_two_le {k N : ℕ} [Nonempty (Fin N)] (hN : 2 ≤ N) (h : (N : ℤ) = k + n)
    (x y : HomotopyGroup (Fin N) (X.space k) (X.base k)) :
    stageClass (E := toOther.obj X) h (x * y) =
      stageClass (E := toOther.obj X) h x + stageClass (E := toOther.obj X) h y := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hN
  exact Canon.StableHomotopy.Spectrum.stageClass_mul (E := toOther.obj X) h x y

/-- The comparison is additive on every stage. -/
theorem stageToOther_mul (j : ℕ) (x y : X.Stage n.toNat ((-n).toNat + 2) j) :
    X.stageToOther n j (x * y) = X.stageToOther n j x + X.stageToOther n j y :=
  X.stageClass_mul_of_two_le n (by omega) (stage_degree n j) x y

/-- The comparison is additive. -/
theorem homotopyGroupToOther_mul (x y : X.homotopyGroup n) :
    X.homotopyGroupToOther n (x * y) =
      X.homotopyGroupToOther n x + X.homotopyGroupToOther n y := by
  induction x, y using DirectLimit.induction₂ with
  | _ i x y =>
    exact (congrArg (X.homotopyGroupToOther n) (map_mul (X.homotopyGroupOf n i) x y).symm).trans
      (X.stageToOther_mul n i x y)

/-- Every stable class comes from a stage. -/
theorem homotopyGroupToOther_surjective : Function.Surjective (X.homotopyGroupToOther n) := by
  intro c
  obtain ⟨N₀, hN⟩ := Canon.StableHomotopy.Spectrum.exists_stageClass_eq c
  obtain ⟨x, hx⟩ := hN ((-n).toNat + 2 + N₀) _ (stage_degree n N₀) (Nat.le_add_left _ _)
  exact ⟨X.homotopyGroupOf n N₀ x, hx⟩

/-- The iterated suspension of a representative of a stage is the bonding map. -/
theorem exists_suspendIter_eq_bonding (j i : ℕ)
    (f : GenLoop (Fin (n.toNat + 2 + j)) (X.space ((-n).toNat + 2 + j))
      (X.base ((-n).toNat + 2 + j))) :
    ∃ f', Representative.suspendIter (E := toOther.obj X) i ⟨_, _, stage_degree n j, f⟩ =
        ⟨_, _, stage_degree n (j + i), f'⟩ ∧
      X.bonding n.toNat ((-n).toNat + 2) j (j + i) (Nat.le_add_right j i) ⟦f⟧ = ⟦f'⟧ := by
  induction i with
  | zero => exact ⟨f, rfl, X.bonding_self _ _ _ _⟩
  | succ i ih =>
    obtain ⟨f', hf, hb⟩ := ih
    refine ⟨X.suspendLoop _ _ f', congrArg Representative.suspend hf, ?_⟩
    refine (X.bonding_succ _ _ (Nat.le_add_right j i) _).trans ?_
    rw [hb]
    rfl

/-- Stage elements with one stable class agree in the colimit. -/
theorem homotopyGroupToOther_injective : Function.Injective (X.homotopyGroupToOther n) := by
  intro x y hxy
  induction x, y using DirectLimit.induction₂ with
  | _ j x y =>
    induction x using Quotient.inductionOn with
    | _ f =>
    induction y using Quotient.inductionOn with
    | _ g =>
    obtain ⟨i, i', k, m, h, p, q, hpq, hp, hq⟩ :=
      Canon.StableHomotopy.Spectrum.exists_areHomotopic_of_mk_eq hxy
    obtain ⟨f', hf, hfb⟩ := X.exists_suspendIter_eq_bonding n j i f
    obtain ⟨g', hg, hgb⟩ := X.exists_suspendIter_eq_bonding n j i' g
    have hi : (-n).toNat + 2 + (j + i) = k := congrArg Representative.index (hf.symm.trans hp)
    have hi' : (-n).toNat + 2 + (j + i') = k := congrArg Representative.index (hg.symm.trans hq)
    obtain rfl : i' = i := by omega
    have ep := hf.symm.trans hp
    have eq' := hg.symm.trans hq
    obtain rfl := hi
    obtain ⟨-, ep⟩ := Sigma.mk.inj ep
    obtain ⟨rfl, ep⟩ := Sigma.mk.inj (eq_of_heq ep)
    obtain rfl : f' = p := congrArg PSigma.snd (eq_of_heq ep)
    obtain ⟨-, eq'⟩ := Sigma.mk.inj eq'
    obtain ⟨-, eq'⟩ := Sigma.mk.inj (eq_of_heq eq')
    obtain rfl : g' = q := congrArg PSigma.snd (eq_of_heq eq')
    change X.homotopyGroupOf n j ⟦f⟧ = X.homotopyGroupOf n j ⟦g⟧
    rw [← X.homotopyGroupOf_bonding n (Nat.le_add_right j i') ⟦f⟧,
      ← X.homotopyGroupOf_bonding n (Nat.le_add_right j i') ⟦g⟧, hfb, hgb]
    exact congrArg (X.homotopyGroupOf n (j + i')) (Quotient.sound hpq)

/-- The isomorphism between the homotopy group of a spectrum and the stable homotopy group of the
other part of the library. -/
def homotopyGroupEquivOther :
    X.homotopyGroup n ≃* Multiplicative ((toOther.obj X).StableHomotopyGroup n) :=
  MulEquiv.ofBijective
    (MonoidHom.mk' (fun x => Multiplicative.ofAdd (X.homotopyGroupToOther n x))
      fun x y => congrArg Multiplicative.ofAdd (X.homotopyGroupToOther_mul n x y))
    ⟨Multiplicative.ofAdd.injective.comp (X.homotopyGroupToOther_injective n),
      Multiplicative.ofAdd.surjective.comp (X.homotopyGroupToOther_surjective n)⟩

variable {X}

/-- The comparison of homotopy groups is natural. -/
theorem homotopyGroupEquivOther_map (f : X ⟶ Y) (x : X.homotopyGroup n) :
    Multiplicative.toAdd (Y.homotopyGroupEquivOther n (Hom.homotopyGroupMap f n x)) =
      stableHomotopyMap (toOther.map f) n
        (Multiplicative.toAdd (X.homotopyGroupEquivOther n x)) := by
  obtain ⟨j, x, rfl⟩ := X.homotopyGroupOf_surjective n x
  induction x using Quotient.inductionOn with
  | _ f => rfl

/-- The comparison of homotopy groups sends trivial groups to trivial groups. -/
theorem subsingleton_toOther_iff (n : ℤ) :
    Subsingleton ((toOther.obj X).StableHomotopyGroup n) ↔ Subsingleton (X.homotopyGroup n) :=
  ((X.homotopyGroupEquivOther n).toEquiv.trans Multiplicative.toAdd).subsingleton_congr.symm

/-- A map is a weak equivalence exactly when it is a stable equivalence of the other part of the library. -/
theorem stableEquivalences_toOther_iff (f : X ⟶ Y) :
    stableEquivalences (toOther.map f) ↔ weakEquivalences f := by
  refine forall_congr' fun k => ?_
  let eX := (X.homotopyGroupEquivOther k).toEquiv.trans Multiplicative.toAdd
  let eY := (Y.homotopyGroupEquivOther k).toEquiv.trans Multiplicative.toAdd
  have e : eY ∘ Hom.homotopyGroupMap f k = stableHomotopyMap (toOther.map f) k ∘ eX :=
    funext (homotopyGroupEquivOther_map k f)
  rw [← eY.comp_bijective, e, eX.bijective_comp]

end SequentialSpectrum
