import Canon.AlgebraicTopology.Spectrum.Equivariant.MahowaldInvariant.C2Stem
import Canon.AlgebraicTopology.Spectrum.StableStem.HopfInvariantOne

/-!
# Geometric fixed points of stable `C₂`-maps

A based `C₂`-map `S^{p+qσ} → S^{m+nσ}` restricts to the map `S^p → S^m` of fixed points, which
represents the image of its class under the geometric fixed point functor.

## Main definitions

* `ComplementaryLemmas.C2SphereMap.fixedPoints`: the map of fixed points.
* `ComplementaryLemmas.IsStableClass`: the stable class of a based map between spheres.
-/

open CategoryTheory.Limits OnePoint Topology Filter SymmetricSpectrum ComplementaryLemmas SignSphere

noncomputable section

namespace ComplementaryLemmas

/-- The inclusion `S^p → S^{p+qσ}` of the fixed points. -/
def SignSphere.incl (p q : ℕ) : C(sphere p, SignSphere p q) :=
  ⟨OnePoint.map fun x => (x, 0), OnePoint.continuous_map (by fun_prop) (by
    rw [coclosedCompact_eq_cocompact, coclosedCompact_eq_cocompact]
    refine IsClosedEmbedding.tendsto_cocompact ⟨isEmbedding_prodMkLeft 0, ?_⟩
    convert isClosed_eq (continuous_snd (X := Fin p → ℝ) (Y := Fin q → ℝ)) continuous_const
      using 1
    exact Set.ext fun z => ⟨fun ⟨x, hx⟩ => hx ▸ rfl, fun h => ⟨z.1, Prod.ext rfl h.symm⟩⟩)⟩

/-- The inclusion of the fixed points is an embedding. -/
theorem SignSphere.isEmbedding_incl (p q : ℕ) : IsEmbedding (incl p q) :=
  ((incl p q).continuous.isClosedEmbedding (Option.map_injective fun _ _ h =>
    congrArg Prod.fst h)).isEmbedding

/-- The class `x ∈ π_l(S⁰)` is the stable class of the based map `f : X⁺ → Y⁺` of one-point
compactifications, for the coordinates `φ` of `X` and `ψ` of `Y`; there must be enough coordinates,
as in the sequence that defines `π_l(S⁰)`. -/
def IsStableClass {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {d e : ℕ}
    (φ : (Fin d → ℝ) ≃ₜ X) (ψ : (Fin e → ℝ) ≃ₜ Y) (f : C(OnePoint X, OnePoint Y)) {l : ℤ}
    (x : stableStem l) : Prop :=
  ∃ (j : ℕ) (hd : l.toNat + j + 2 = d) (he : (-l).toNat + j + 2 = e) (hf : f ∞ = ∞),
    x = colimit.ι (stableStemLevels l) j (Additive.ofMul (sphereClass
      ((Homeomorph.piCongrLeft (finCongr hd)).trans φ)
      ((Homeomorph.piCongrLeft (finCongr he)).trans ψ) f hf))

end ComplementaryLemmas

namespace ComplementaryLemmas.C2SphereMap

/-- A `C₂`-map carries fixed points to fixed points. -/
theorem exists_incl_eq (f : C2SphereMap) (z : sphere f.p) :
    ∃ w, incl f.m f.n w = f.map (incl f.p f.q z) := by
  have h := f.isEquivariant.2 (incl f.p f.q z)
  have hz : SignSphere.flip (incl f.p f.q z) = incl f.p f.q z := by
    induction z using OnePoint.rec with
    | infty => rfl
    | coe x => exact congrArg OnePoint.some (Prod.ext rfl neg_zero)
  rw [hz] at h
  generalize f.map (incl f.p f.q z) = w at h
  induction w using OnePoint.rec with
  | infty => exact ⟨∞, rfl⟩
  | coe w =>
    have hw : w.2 = -w.2 := congrArg (fun v : (Fin f.m → ℝ) × (Fin f.n → ℝ) => v.2)
      (OnePoint.coe_injective h)
    exact ⟨w.1, congrArg OnePoint.some (Prod.ext rfl (self_eq_neg.1 hw).symm)⟩

/-- The map `f^{C₂} : S^p → S^m` of fixed points of a based `C₂`-map `f : S^{p+qσ} → S^{m+nσ}`. It
represents the image of the class of `f` under the geometric fixed point functor `Φ^{C₂}`. -/
def fixedPoints (f : C2SphereMap) : C(sphere f.p, sphere f.m) :=
  ⟨fun z => (f.exists_incl_eq z).choose, (isEmbedding_incl f.m f.n).continuous_iff.2
    ((f.map.continuous.comp (incl f.p f.q).continuous).congr fun z =>
      (f.exists_incl_eq z).choose_spec.symm)⟩

end ComplementaryLemmas.C2SphereMap
