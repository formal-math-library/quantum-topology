import Canon.Bridge.Proofs.StableHomotopy.StageSquares
import Canon.Lemmas.StableHomotopy.StabilisationColimit
import Canon.Lemmas.StableHomotopy.StageEmbeddings
import Canon.Lemmas.StableHomotopy.TorsionCriterion
import Canon.Other.Proofs.Lemmas.StableHomotopy.BordismFiniteness

/-!
# The characters of `π_n MTH` have powers with logarithms

The stage of `n + 3` coordinates has the homotopy of the bordism spectrum of as many coordinates,
which in degree `n` is that of `MTH` and so is finitely generated up to an exponent. The later
stages are reached from it by surjections in that degree, and so is their colimit.

## Main statements

* `SymmetryType.Stabilization.surjective_homotopyGroupMap_stabilization_three`: the stage of
  `n + 3` coordinates maps onto `π_j MTH` for `j ≤ n + 3`.
* `SymmetryType.Stabilization.charactersHaveLogarithms_madsenTillmann`: a character of `π_n MTH`
  has a positive power with a logarithm.
-/

noncomputable section

open CategoryTheory Matrix StiefelThom Topology
open Canon.StableHomotopy (StableSymmetryType)

namespace SequentialSpectrum

variable (k : ℤ) {X Y : SequentialSpectrum.{0}} {E E' : Canon.StableHomotopy.Spectrum}

/-- A map is onto on `π_k` when it is so read through comparisons with the other part of the library, the
first onto and the second injective. -/
theorem surjective_homotopyGroupMap_of_square (σ : X ⟶ Y) (C : X ⟶ ofOther.obj E)
    (C' : Y ⟶ ofOther.obj E') (F : E ⟶ E') (h : σ ≫ C' = C ≫ ofOther.map F)
    (hC : Function.Surjective (C.homotopyGroupMap k))
    (hC' : Function.Injective (C'.homotopyGroupMap k))
    (hF : Function.Surjective (Canon.StableHomotopy.Spectrum.stableHomotopyMap F k)) :
    Function.Surjective (σ.homotopyGroupMap k) := by
  intro y
  let e := (ofOther.obj E).homotopyGroupEquivOther k
  let e' := (ofOther.obj E').homotopyGroupEquivOther k
  obtain ⟨a, ha⟩ := hF (Multiplicative.toAdd (e' (C'.homotopyGroupMap k y)))
  obtain ⟨b, hb⟩ := e.surjective (Multiplicative.ofAdd a)
  obtain ⟨c, rfl⟩ := hC b
  refine ⟨c, hC' (e'.injective (Multiplicative.toAdd.injective ?_))⟩
  refine Eq.trans ?_ ha
  rw [← Hom.homotopyGroupMap_comp, h, Hom.homotopyGroupMap_comp]
  refine (homotopyGroupEquivOther_map k (ofOther.map F) _).trans ?_
  exact congrArg (Canon.StableHomotopy.Spectrum.stableHomotopyMap F k)
    (congrArg Multiplicative.toAdd hb)

/-- A quotient of the `π_k` of a spectrum that is compared with one whose `π_k` embeds in a group
finitely generated up to an exponent has characters with logarithms of powers. -/
theorem charactersHaveLogarithms_of_surjective (C : X ⟶ ofOther.obj E)
    (hC : Function.Bijective (C.homotopyGroupMap k)) (F : E ⟶ E')
    (hF : Function.Injective (Canon.StableHomotopy.Spectrum.stableHomotopyMap F k))
    (hfg : Canon.FGUpToExponent (E'.StableHomotopyGroup k)) (p : X ⟶ Y)
    (hp : Function.Surjective (p.homotopyGroupMap k)) :
    CharactersHaveLogarithms (Y.homotopyGroup k) := fun χ => by
  have hE := hfg.of_injective
    (AddMonoidHom.mk' _ (Canon.StableHomotopy.Spectrum.stableHomotopyMap_add F)) hF
  let e := (MulEquiv.ofBijective _ hC).trans ((ofOther.obj E).homotopyGroupEquivOther k)
  let f : Multiplicative (E.StableHomotopyGroup k) →* Y.homotopyGroup k :=
    (p.homotopyGroupMap k).comp e.symm.toMonoidHom
  have hf : Function.Surjective f := hp.comp e.symm.surjective
  have hY : Canon.FGUpToExponent (Additive (Y.homotopyGroup k)) :=
    hE.of_surjective (MonoidHom.toAdditiveRight f) hf
  obtain ⟨d, hd, ψ, hψ⟩ := hY.exists_exp_eq_pow (MonoidHom.toAdditive χ)
  exact ⟨d, hd, AddMonoidHom.toMultiplicativeRight ψ, fun a => hψ (Additive.ofMul a)⟩

end SequentialSpectrum

namespace SymmetryType.Stabilization

variable {m : ℕ} {H : Type} [Group H] [TopologicalSpace H] {S : SymmetryType (m + 1) H}
  (T : S.Stabilization)

/-- The comparison of `Σ^{n+j+3} MTH_{n+j+3}` with the bordism spectrum of as many coordinates. -/
abbrev stageToBordism (j : ℕ) : T.madsenTillmannSuspension (j + 3) ⟶ SequentialSpectrum.ofOther.obj
    (T.toStableSymmetryType.bordismSpectrum (Finset.range (m + 1 + 3 + j))) :=
  (T.stableModelComparison j).spectrumMap

/-- The comparisons of the stages are weak equivalences. -/
theorem weakEquivalences_stageToBordism (j : ℕ) :
    SequentialSpectrum.weakEquivalences (T.stageToBordism j) :=
  (T.stableModelComparison j).weakEquivalences_spectrumMap (T.stableSection j)

/-- A stabilisation map from the stage of at least `n + 3` coordinates is onto in degrees at most
`n + 3`. -/
theorem surjective_homotopyGroupMap_suspensionMap {k : ℤ} (hk : k ≤ (m + 1 + 3 : ℕ)) (j : ℕ) :
    Function.Surjective ((T.suspensionMap (j + 3)).homotopyGroupMap k) := by
  have hk' : k ≤ ((m + 1 + 3 + j : ℕ) : ℤ) := by omega
  have hF := (T.toStableSymmetryType.stableHomotopyMap_bordismSequence (m := m + 1 + 3 + j)
    (fun h => absurd h (by omega)) (k := k) (Nat.le_succ _)).2 hk'
  exact SequentialSpectrum.surjective_homotopyGroupMap_of_square
    (E := T.toStableSymmetryType.bordismSpectrum (Finset.range (m + 1 + 3 + j)))
    (E' := T.toStableSymmetryType.bordismSpectrum (Finset.range (m + 1 + 3 + (j + 1))))
    k (T.suspensionMap (j + 3)) (T.stageToBordism j) (T.stageToBordism (j + 1))
    (T.toStableSymmetryType.bordismMap _) (T.suspensionMap_stableModelComparison j)
    (T.weakEquivalences_stageToBordism j k).2 (T.weakEquivalences_stageToBordism (j + 1) k).1 hF

/-- The maps to `MTH` commute with stabilisation. -/
theorem suspensionMap_stabilization_succ (k : ℕ) :
    T.suspensionMap k ≫ T.stabilization (k + 1) = T.stabilization k :=
  SequentialSpectrum.colimitIncl_comp T.madsenTillmannSuspension T.suspensionMap k

/-- The stage of `n + 3` coordinates maps onto `π_j MTH` for `j ≤ n + 3`. -/
theorem surjective_homotopyGroupMap_stabilization_three {k : ℤ} (hk : k ≤ (m + 1 + 3 : ℕ)) :
    Function.Surjective ((T.stabilization 3).homotopyGroupMap k) := by
  intro z
  have push : ∀ (i : ℕ) x, (T.stabilization i).homotopyGroupMap k x = z →
      ∃ x', (T.stabilization (i + 1)).homotopyGroupMap k x' = z := fun i x hx =>
    ⟨_, (SequentialSpectrum.Hom.homotopyGroupMap_comp _ _ _ _).symm.trans
      ((congrArg (fun φ => SequentialSpectrum.Hom.homotopyGroupMap φ k x)
        (T.suspensionMap_stabilization_succ i)).trans hx)⟩
  obtain ⟨d, x, hx⟩ := SequentialSpectrum.exists_homotopyGroupMap_colimitIncl_eq
    T.madsenTillmannSuspension T.suspensionMap T.isClosedEmbedding_suspensionMap_app
    T.t1Space_madsenTillmannSuspension_space 0 k z
  have h : ∀ d, (∃ x, (T.stabilization (d + 3)).homotopyGroupMap k x = z) →
      ∃ x, (T.stabilization 3).homotopyGroupMap k x = z := by
    intro d
    induction d with
    | zero => exact id
    | succ d ih =>
      rintro ⟨x, hx⟩
      obtain ⟨w, rfl⟩ := T.surjective_homotopyGroupMap_suspensionMap hk d x
      exact ih ⟨w, (congrArg (fun φ => SequentialSpectrum.Hom.homotopyGroupMap φ k w)
        (T.suspensionMap_stabilization_succ (d + 3))).symm.trans
          ((SequentialSpectrum.Hom.homotopyGroupMap_comp _ _ _ _).trans hx)⟩
  obtain ⟨x₁, h₁⟩ := push _ x hx
  obtain ⟨x₂, h₂⟩ := push _ x₁ h₁
  obtain ⟨x₃, h₃⟩ := push _ x₂ h₂
  exact h (0 + d) ⟨x₃, h₃⟩

/-- A character of `π_n MTH` has a positive power with a logarithm, `n = m + 1`. -/
theorem charactersHaveLogarithms_madsenTillmann :
    SequentialSpectrum.CharactersHaveLogarithms
      (T.madsenTillmann.homotopyGroup (((m + 1 + 1 : ℕ) : ℤ) - 1)) := by
  have hd : ((m + 1 + 1 : ℕ) : ℤ) - 1 = ((m + 1 : ℕ) : ℤ) := by push_cast; ring
  rw [hd]
  have hF := (T.toStableSymmetryType.bijective_toStable_range (m := m + 1 + 3 + 0)
    (fun h => absurd h (by omega)) (k := ((m + 1 : ℕ) : ℤ)) (by omega)).1
  have hs : ∀ i, i = 3 →
      Function.Surjective ((T.stabilization i).homotopyGroupMap ((m + 1 : ℕ) : ℤ)) := fun i hi => by
    subst hi
    exact T.surjective_homotopyGroupMap_stabilization_three (by omega)
  exact SequentialSpectrum.charactersHaveLogarithms_of_surjective
    (X := T.madsenTillmannSuspension (0 + 3)) (Y := T.madsenTillmann)
    (E := T.toStableSymmetryType.bordismSpectrum (Finset.range (m + 1 + 3 + 0)))
    (E' := T.toStableSymmetryType.stableBordismSpectrum)
    ((m + 1 : ℕ) : ℤ) (T.stageToBordism 0) (T.weakEquivalences_stageToBordism 0 _)
    (T.toStableSymmetryType.toStable (Finset.range (m + 1 + 3 + 0))) hF
    (T.toStableSymmetryType.fgUpToExponent_stableBordismSpectrum (m + 1)) (T.stabilization (0 + 3))
    (hs (0 + 3) (Nat.zero_add 3))

end SymmetryType.Stabilization

end
