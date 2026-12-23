/-
Highest roots, dual Coxeter numbers and the weights of a level in the two parts of the library.
-/
import Canon.Bridge.Proofs.QuantumLie.SimpleDatum
import Canon.Lemmas.RootSystem.HighestExists
import Canon.Lemmas.RootSystem.LevelWeights
import Canon.Lemmas.RootSystem.LongestLength
import Canon.Other.Proofs.Lemmas.QuantumGroup.Alcove.Bounds
import Canon.Other.Proofs.Lemmas.QuantumGroup.WeylGroupFiniteType
import Canon.RootSystem.LacingNumber

/-!
# The weights of a level as an alcove of the other part of the library

For the Cartan datum of a simple Lie algebra the positive roots and the dual Coxeter numbers of
the two parts of the library agree, and the dominant weights of level `k` are the fundamental alcove of the
other part of the library at `m (k + h^∨)`, for the lacing number `m`.

## Main statements

* `QuantumGroup.CartanDatum.mem_positiveRoots_toOther`
* `QuantumGroup.CartanDatum.isHighestRoot_toOther`
* `QuantumGroup.CartanDatum.dualCoxeterNumber_toOther`
* `QuantumGroup.CartanDatum.fundamentalAlcove_toOther`
-/

noncomputable section

namespace QuantumGroup

namespace CartanDatum

variable {I : Type*} [Fintype I] (C : CartanDatum I)

/-- The positive roots agree: coefficient functions of positive roots are positive roots. -/
theorem mem_positiveRoots_toOther {x : I →₀ ℤ} :
    x ∈ C.toOther.positiveRoots ↔ ⇑x ∈ C.positiveRoots := by
  constructor
  · rintro ⟨⟨g, hg, i, rfl⟩, hnn⟩
    obtain ⟨w, rfl⟩ := C.toOther.exists_wordProd_eq hg
    refine ⟨C.mem_roots_iff_exists_wordProd.2 ⟨w, i, ?_⟩, fun j => hnn j⟩
    rw [wordProd_toOther_apply]
  · rintro ⟨hx, hnn⟩
    obtain ⟨w, i, hw⟩ := C.mem_roots_iff_exists_wordProd.1 hx
    refine ⟨⟨_, C.toOther.wordProd_mem_weylGroup w, i, ?_⟩, fun j => hnn j⟩
    rw [wordProd_toOther_apply]
    exact DFunLike.coe_injective hw

/-- The pairing with an element of the root lattice agrees. -/
theorem weightPairing_toOther (μ : I → ℤ) (β : I →₀ ℤ) :
    C.toOther.weightPairing μ β = C.form β μ := by
  classical
  simp [Canon.CartanDatum.weightPairing, form, Finsupp.linearCombination_apply,
    Finsupp.sum_fintype]

omit [Fintype I] in
/-- The Weyl vectors agree. -/
theorem weylVector_toOther : C.toOther.weylVector = C.rho := rfl

variable {C}

/-- The highest root is the highest root of the other part of the library. -/
theorem isHighestRoot_toOther (hC : C.IsSimple) :
    C.toOther.IsHighestRoot (Finsupp.equivFunOnFinite.symm C.highestRoot) := by
  classical
  have hg := hC.1.isGreatest_highestRoot hC.2.1
  refine ⟨(C.mem_positiveRoots_toOther).2 ⟨by simpa using hg.1, ?_⟩, fun γ hγ j => ?_⟩
  · simpa using C.highestRoot_nonneg
  · simpa using hg.2 ((C.mem_positiveRoots_toOther).1 hγ).1 j

/-- The dual Coxeter numbers agree. -/
theorem dualCoxeterNumber_toOther (hC : C.IsSimple) :
    C.toOther.dualCoxeterNumber = C.dualCoxeterNumber := by
  have h := isHighestRoot_toOther hC
  have hset : {θ | C.toOther.IsHighestRoot θ} = {Finsupp.equivFunOnFinite.symm C.highestRoot} :=
    Set.ext fun θ => ⟨fun hθ => hθ.unique h, fun e => e ▸ h⟩
  rw [Canon.CartanDatum.dualCoxeterNumber, hset, Set.image_singleton, csSup_singleton,
    weightPairing_toOther, form_toOther_self, weylVector_toOther, dualCoxeterNumber,
    corootPairing]
  simp

/-- The ratio of the root lengths is the lacing number of the other part of the library. -/
theorem lacingNumber_toOther_eq_rootLengthRatio (hC : C.IsSimple) :
    C.toOther.lacingNumber = C.rootLengthRatio :=
  C.lacingNumber_toOther hC

/-- The weights of level `k` form the fundamental alcove at `m (k + h^∨)`. -/
theorem fundamentalAlcove_toOther (hC : C.IsSimple) (k : ℕ) :
    C.toOther.fundamentalAlcove (C.rootLengthRatio * (k + C.dualCoxeterNumber)) =
      C.levelWeights k := by
  classical
  have hD := C.isSimple_toOther hC
  have hθ := isHighestRoot_toOther hC
  obtain ⟨φ, hφ⟩ := hD.exists_isHighestShortRoot
  set θ : I →₀ ℤ := Finsupp.equivFunOnFinite.symm C.highestRoot with hθdef
  have hcoe : ⇑θ = C.highestRoot := Finsupp.coe_equivFunOnFinite_symm _
  have hroot : C.highestRoot ∈ C.roots :=
    (hC.1.isGreatest_highestRoot hC.2.1).1
  have hpos : 0 < C.rootNorm C.highestRoot := C.rootNorm_pos_of_mem_roots hroot
  have hwall : ∀ θ', C.toOther.IsAlcoveWallRoot
      (C.rootLengthRatio * (k + C.dualCoxeterNumber)) θ' ↔ C.toOther.IsHighestRoot θ' := by
    intro θ'
    rw [Canon.CartanDatum.IsAlcoveWallRoot, if_pos (by
      rw [lacingNumber_toOther_eq_rootLengthRatio hC]; exact dvd_mul_right _ _)]
    rfl
  have hlen : (C.rootLengthRatio : ℤ) * C.toOther.form φ φ = C.rootNorm C.highestRoot := by
    rw [← lacingNumber_toOther_eq_rootLengthRatio hC, ← hD.form_highestRoot hθ hφ,
      form_toOther_self, hcoe]
  ext x
  rw [levelWeights_eq_alcoveLong, alcoveLong, alcoveOf, Set.mem_ofPred_eq,
    Canon.CartanDatum.fundamentalAlcove, Set.mem_ofPred_eq]
  have hx : C.corootPairing C.highestRoot (x + C.rho) * C.rootNorm C.highestRoot =
      2 * C.toOther.weightPairing (x + C.toOther.weylVector) θ := by
    rw [corootPairing_mul_rootNorm C hroot, weightPairing_toOther, hcoe, weylVector_toOther]
  have hbound : C.corootPairing C.highestRoot (x + C.rho) <
        ((k + C.dualCoxeterNumber : ℕ) : ℤ) ↔
      2 * C.toOther.weightPairing (x + C.toOther.weylVector) θ <
        ((C.rootLengthRatio * (k + C.dualCoxeterNumber) : ℕ) : ℤ) * C.toOther.form φ φ := by
    rw [← hx, Nat.cast_mul, mul_comm (C.rootLengthRatio : ℤ), mul_assoc, hlen,
      mul_lt_mul_iff_left₀ hpos]
  constructor
  · rintro ⟨hdom, hb⟩
    refine ⟨hC.1, hC.2.1, fun i => ?_, hbound.2 (hb φ θ hφ ((hwall θ).2 hθ))⟩
    have := hdom i
    simp [weylVector_toOther, rho] at this
    omega
  · rintro ⟨-, -, hdom, hb⟩
    refine ⟨fun i => ?_, fun φ' θ' hφ' hθ' => ?_⟩
    · have := hdom i
      simp [weylVector_toOther, rho]
      omega
    · obtain rfl := ((hwall θ').1 hθ').unique hθ
      obtain rfl := hφ'.unique hφ
      exact hbound.1 hb

end CartanDatum

end QuantumGroup

end
