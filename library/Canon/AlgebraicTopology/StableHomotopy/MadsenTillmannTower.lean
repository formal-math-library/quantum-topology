import Canon.AlgebraicTopology.StableHomotopy.Colimit
import Canon.AlgebraicTopology.StableHomotopy.MadsenTillmann
import Canon.AlgebraicTopology.TQFT.SymmetryType.Stabilization

/-!
# The stable Madsen–Tillmann spectrum of a symmetry type

Let `(H_m, ρ_m, i_m)` be a stabilization of a symmetry type in dimension `n`. The homomorphisms
`i_m : H_m → H_{m+1}`, which lie over the block embeddings `O(m) → O(m + 1)`, induce stabilisation
maps `Σᵐ MTH_m → Σᵐ⁺¹ MTH_{m+1}` of the suspended Madsen–Tillmann spectra, and the stable
Madsen–Tillmann spectrum `MTH` is the colimit of the resulting sequence (Freed–Hopkins, §7.1).

## Main definitions

* `SymmetryType.Stabilization.madsenTillmannSuspension T k`: the spectrum `Σᵐ MTH_m`, `m = n + k`.
* `SymmetryType.Stabilization.suspensionMap T k`: the map `Σᵐ MTH_m → Σᵐ⁺¹ MTH_{m+1}`.
* `SymmetryType.Stabilization.StageRel T q`: the relation on the disjoint union of the `q`-th
  spaces of the spectra `Σᵐ MTH_m` that the colimit divides out.
* `SymmetryType.Stabilization.madsenTillmann T`: the stable Madsen–Tillmann spectrum `MTH`.
* `SymmetryType.Stabilization.stabilization T k`: the map `Σᵐ MTH_m → MTH`.
-/

open Matrix CategoryTheory StiefelThom

namespace SymmetryType.Stabilization

variable {n : ℕ} {H : Type} [Group H] [TopologicalSpace H] {S : SymmetryType n H}
  (T : S.Stabilization)

/-- The homomorphism `ρ_{n+k} : H_{n+k} → O(n + k)` of a stabilization, as a continuous
homomorphism. -/
def continuousRep (k : ℕ) : T.group k →ₜ* orthogonalGroup (Fin (n + k)) ℝ :=
  ⟨T.ρ k, T.continuous_ρ k⟩

/-- The suspended Madsen–Tillmann spectrum `Σᵐ MTH_m = Thom(BH_m; ℝᵐ - V_m)` of a stabilization
`(H_m, ρ_m, i_m)` of a symmetry type in dimension `n`, for `m = n + k`. -/
noncomputable def madsenTillmannSuspension (k : ℕ) : SequentialSpectrum.{0} :=
  SequentialSpectrum.madsenTillmannSuspension (T.continuousRep k)

/-- The stabilisation map `Σᵐ MTH_m → Σᵐ⁺¹ MTH_{m+1}` of a stabilization of a symmetry type, for
`m = n + k`: the map of Thom spectra over the map `BH_m → BH_{m+1}` induced by
`i_m : H_m → H_{m+1}`, which pulls the bundle `V_{m+1}` back to `ℝ ⊕ V_m`. On the `q`-th spaces
it is `[e, A, v] ↦ [i_m e, (e₀, A), (v, 0)]`, where `e₀` is the new coordinate vector. -/
noncomputable def suspensionMap (k : ℕ) :
    T.madsenTillmannSuspension k ⟶ T.madsenTillmannSuspension (k + 1) :=
  spectrumStab (ρ := T.ρ k) (ρ' := T.ρ (k + 1)) (φ := T.incl k)
    (fun γ => congrArg Subtype.val (T.ρ_incl k γ)) (f := MilnorJoin.mapFun (T.incl k))
    (fun γ p => MilnorJoin.mapFun_smul (T.incl k) γ p)
    (MilnorJoin.continuous_mapFun (T.continuous_incl k)) true

/-- The relation on the disjoint union of the `q`-th spaces of the spectra `Σᵐ MTH_m` that the
colimit divides out: a point of the `q`-th space of `Σᵐ MTH_m` is related to its image in the
`q`-th space of `Σᵐ⁺¹ MTH_{m+1}` under the stabilisation map. -/
def StageRel (q : ℕ) (a b : Σ k, (T.madsenTillmannSuspension k).space q) : Prop :=
  b = ⟨a.1 + 1, SequentialSpectrum.Hom.app (T.suspensionMap a.1) q a.2⟩

/-- The base points of all the spectra `Σᵐ MTH_m` have one class. -/
theorem stageRel_base (q k : ℕ) :
    Quot.mk (T.StageRel q) ⟨k, (T.madsenTillmannSuspension k).base q⟩ =
      Quot.mk (T.StageRel q) ⟨0, (T.madsenTillmannSuspension 0).base q⟩ := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [← ih]
    refine (Quot.sound ?_).symm
    exact congrArg (fun x => (⟨k + 1, x⟩ : Σ k, (T.madsenTillmannSuspension k).space q))
      ((T.suspensionMap k).app_base q).symm

/-- The structure maps of the spectra `Σᵐ MTH_m` take related points to points with one class. -/
theorem stageRel_structMap (q : ℕ) (t : unitInterval)
    {a b : Σ k, (T.madsenTillmannSuspension k).space q} (h : T.StageRel q a b) :
    Quot.mk (T.StageRel (q + 1)) ⟨a.1, (T.madsenTillmannSuspension a.1).structMap q (t, a.2)⟩ =
      Quot.mk (T.StageRel (q + 1))
        ⟨b.1, (T.madsenTillmannSuspension b.1).structMap q (t, b.2)⟩ := by
  subst h
  exact Quot.sound (congrArg
    (fun x => (⟨a.1 + 1, x⟩ : Σ k, (T.madsenTillmannSuspension k).space (q + 1)))
    ((T.suspensionMap a.1).app_structMap q t a.2).symm)

/-- The stable Madsen–Tillmann spectrum `MTH` of a stabilization `(H_m, ρ_m, i_m)` of a symmetry
type in dimension `n`: the colimit of the sequence
`Σⁿ MTH_n → Σⁿ⁺¹ MTH_{n+1} → Σⁿ⁺² MTH_{n+2} → ⋯` of the suspended Madsen–Tillmann spectra
`Σᵐ MTH_m = Thom(BH_m; ℝᵐ - V_m)` along the stabilisation maps induced by the homomorphisms
`i_m : H_m → H_{m+1}`.

See more: freed-hopkins-reflection-positivity-invertible-phases p.55
See more: freed-hopkins-reflection-positivity-invertible-phases p.56
See more: freed-hopkins-reflection-positivity-invertible-phases p.56
Convention: the spectra `Σᵐ MTH_m` are taken in the Grassmannian model `SequentialSpectrum.madsenTillmannSuspension`, and the colimit is formed space by space, as the quotient of the disjoint union of the `q`-th spaces that identifies each point with its image under the stabilisation map. -/
noncomputable def madsenTillmann : SequentialSpectrum.{0} where
  space q := Quot (T.StageRel q)
  base q := Quot.mk _ ⟨0, (T.madsenTillmannSuspension 0).base q⟩
  structMap q := ⟨fun p => Quot.lift
      (fun a : Σ k, (T.madsenTillmannSuspension k).space q =>
        Quot.mk (T.StageRel (q + 1)) ⟨a.1, (T.madsenTillmannSuspension a.1).structMap q (p.1, a.2)⟩)
      (fun _ _ h => T.stageRel_structMap q p.1 h) p.2,
    isQuotientMap_quot_mk.continuous_lift_prod_right (continuous_prod_sigma fun k =>
      continuous_quot_mk.comp
        (continuous_sigmaMk.comp ((T.madsenTillmannSuspension k).structMap q).continuous))⟩
  structMap_zero q := Quot.ind fun a =>
    (congrArg (fun x => Quot.mk (T.StageRel (q + 1)) ⟨a.1, x⟩)
      ((T.madsenTillmannSuspension a.1).structMap_zero q a.2)).trans (T.stageRel_base (q + 1) a.1)
  structMap_one q := Quot.ind fun a =>
    (congrArg (fun x => Quot.mk (T.StageRel (q + 1)) ⟨a.1, x⟩)
      ((T.madsenTillmannSuspension a.1).structMap_one q a.2)).trans (T.stageRel_base (q + 1) a.1)
  structMap_base q t := congrArg (fun x => Quot.mk (T.StageRel (q + 1)) ⟨0, x⟩)
    ((T.madsenTillmannSuspension 0).structMap_base q t)

/-- The stabilisation map `Σᵐ MTH_m → MTH` of a stabilization of a symmetry type in dimension
`n`, for `m = n + k`: the canonical map to the colimit, which takes a point to its class. -/
noncomputable def stabilization (k : ℕ) : T.madsenTillmannSuspension k ⟶ T.madsenTillmann where
  app q := ⟨fun x => Quot.mk (T.StageRel q) ⟨k, x⟩, continuous_quot_mk.comp continuous_sigmaMk⟩
  app_base q := T.stageRel_base q k
  app_structMap _ _ _ := rfl

end SymmetryType.Stabilization
