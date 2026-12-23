import Canon.AlgebraicTopology.StableHomotopy.Colimit
import Canon.AlgebraicTopology.StableHomotopy.ZeroMorphisms
import Canon.Lemmas.SymmetryType.SphereQuotient

/-!
# The equivariant Madsen–Tillmann spectra of a symmetry type

Let `(H_m, ρ_m, i_m)` be a stabilization of a symmetry type in dimension `n ≥ 1`, with extended
symmetry groups `Ĥ_m`, homomorphisms `ρ̂_m : Ĥ_m → {±1} × O(m)` and `î_m : Ĥ_m → Ĥ_{m+1}`. The
extension `Ĥ_m` of `H_m` by `{±1}` gives an involution `β` of `BH_m` and of the vector bundle
`V_m`, and so a `ℤ/2`-spectrum `Σᵐ MTH_m^β`. This file defines these spectra for all `m ≥ n`, the
equivariant stabilisation maps between them, their colimit `MTH^β` with the maps to it, and the
equivariant collapse map of the universal family of `H_m`-spheres, on which Freed–Hopkins,
Theorem 7.30, reads whether a class of maps out of `Σᵐ MTH_m^β` extends over `MTH^β`.

The colimit of a sequence of naive `G`-spectra is formed space by space, as a quotient of the
disjoint union of the spaces of the sequence; its underlying spectrum is the colimit
`SequentialSpectrum.colimit` of the underlying spectra.

## Main definitions

* `GSpectrum.colimit F f`: the colimit of a sequence `f m : F m ⟶ F (m + 1)` of naive
  `G`-spectra, and `GSpectrum.colimitIncl F f m`: the map `F m ⟶ colimit F f`.
* `SymmetryType.Stabilization.equivariantMadsenTillmannSuspension T k`: the `ℤ/2`-spectrum
  `Σᵐ MTH_m^β` for `m = n + k`.
* `SymmetryType.Stabilization.equivariantSuspensionMap T k`: the equivariant stabilisation map
  `Σᵐ MTH_m^β → Σᵐ⁺¹ MTH_{m+1}^β`.
* `SymmetryType.Stabilization.equivariantMadsenTillmann T`: the `ℤ/2`-spectrum `MTH^β`.
* `SymmetryType.Stabilization.toEquivariantMadsenTillmann T k`: the map `Σᵐ MTH_m^β → MTH^β`.
* `SymmetryType.Stabilization.equivariantRestriction T k Y`: the restriction map
  `[MTH^β, Y] → [Σᵐ MTH_m^β, Y]` of classes of maps of Borel `ℤ/2`-spectra.
* `SymmetryType.Stabilization.sphereFamily T k`: the collapse map
  `Σᵐ (BH_{m+1}^β)₊ → Σᵐ MTH_m^β` of the universal family of `H_m`-spheres.
-/

universe u

open Matrix CategoryTheory StiefelThom
open scoped unitInterval

namespace GSpectrum

variable {G : Type u} [Group G] [TopologicalSpace G]
  (F : ℕ → GSpectrum.{u} G) (f : ∀ m, F m ⟶ F (m + 1))

/-- The relation on the disjoint union of the spaces `(F m)_n` of a sequence
`F 0 → F 1 → F 2 → ⋯` of naive `G`-spectra that the colimit divides out: a point of `(F m)_n` is
related to its image in `(F (m + 1))_n` under the map `f m`. -/
def ColimitRel (n : ℕ) (a b : Σ m, (F m).space n) : Prop :=
  b = ⟨a.1 + 1, SequentialSpectrum.Hom.app (f a.1).hom n a.2⟩

/-- The base points of the spaces `(F m)_n` have one class. -/
theorem quot_colimitRel_base (n m : ℕ) :
    Quot.mk (ColimitRel F f n) ⟨m, (F m).base n⟩ = Quot.mk _ ⟨0, (F 0).base n⟩ := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [← ih]
    refine (Quot.sound ?_).symm
    exact congrArg (fun x => (⟨m + 1, x⟩ : Σ m, (F m).space n)) ((f m).hom.app_base n).symm

/-- The structure maps of the spectra `F m` carry related points to points of one class. -/
theorem quot_colimitRel_structMap {n : ℕ} (t : I) {a b : Σ m, (F m).space n}
    (h : ColimitRel F f n a b) :
    Quot.mk (ColimitRel F f (n + 1)) ⟨a.1, (F a.1).structMap n (t, a.2)⟩ =
      Quot.mk _ ⟨b.1, (F b.1).structMap n (t, b.2)⟩ := by
  subst h
  exact Quot.sound (congrArg (fun x => (⟨a.1 + 1, x⟩ : Σ m, (F m).space (n + 1)))
    ((f a.1).hom.app_structMap n t a.2).symm)

/-- The actions of `G` on the spectra `F m` carry related points to related points. -/
theorem colimitRel_act {n : ℕ} (g : G) {a b : Σ m, (F m).space n} (h : ColimitRel F f n a b) :
    ColimitRel F f n ⟨a.1, (F a.1).act n g a.2⟩ ⟨b.1, (F b.1).act n g b.2⟩ := by
  subst h
  exact congrArg (fun x => (⟨a.1 + 1, x⟩ : Σ m, (F m).space n)) ((f a.1).hom_act n g a.2).symm

variable [LocallyCompactSpace G]

/-- The colimit of a sequence of naive `G`-spectra `F 0 → F 1 → F 2 → ⋯`, formed space by space:
the `n`-th space is the quotient of the disjoint union of the spaces `(F m)_n` that identifies
each point with its image under the map `f m`, its base point is the class of the base points,
and the structure maps and the action of `G` are induced by those of the spectra `F m`. -/
def colimit : GSpectrum.{u} G where
  space n := Quot (ColimitRel F f n)
  base n := Quot.mk _ ⟨0, (F 0).base n⟩
  structMap n := ⟨fun p => Quot.lift
      (fun a : Σ m, (F m).space n =>
        (Quot.mk _ ⟨a.1, (F a.1).structMap n (p.1, a.2)⟩ : Quot (ColimitRel F f (n + 1))))
      (fun _ _ h => quot_colimitRel_structMap F f p.1 h) p.2,
    isQuotientMap_quot_mk.continuous_lift_prod_right (continuous_prod_sigma fun m =>
      continuous_quot_mk.comp (continuous_sigmaMk.comp ((F m).structMap n).continuous))⟩
  structMap_zero n := Quot.ind fun a =>
    (congrArg (fun x => (Quot.mk _ ⟨a.1, x⟩ : Quot (ColimitRel F f (n + 1))))
      ((F a.1).structMap_zero n a.2)).trans (quot_colimitRel_base F f (n + 1) a.1)
  structMap_one n := Quot.ind fun a =>
    (congrArg (fun x => (Quot.mk _ ⟨a.1, x⟩ : Quot (ColimitRel F f (n + 1))))
      ((F a.1).structMap_one n a.2)).trans (quot_colimitRel_base F f (n + 1) a.1)
  structMap_base n t := congrArg (fun x => (Quot.mk _ ⟨0, x⟩ : Quot (ColimitRel F f (n + 1))))
    ((F 0).structMap_base n t)
  act n g := Quot.map (fun a : Σ m, (F m).space n => ⟨a.1, (F a.1).act n g a.2⟩)
    fun _ _ h => colimitRel_act F f g h
  act_one n := Quot.ind fun a => congrArg (fun x => Quot.mk _ (⟨a.1, x⟩ : Σ m, (F m).space n))
    ((F a.1).act_one n a.2)
  act_mul n g h := Quot.ind fun a => congrArg (fun x => Quot.mk _ (⟨a.1, x⟩ : Σ m, (F m).space n))
    ((F a.1).act_mul n g h a.2)
  continuous_act n := isQuotientMap_quot_mk.continuous_lift_prod_right (continuous_prod_sigma
    fun m => continuous_quot_mk.comp (continuous_sigmaMk.comp ((F m).continuous_act n)))
  act_base n g := congrArg (fun x => Quot.mk _ (⟨0, x⟩ : Σ m, (F m).space n))
    ((F 0).act_base n g)
  act_structMap n g t := Quot.ind fun a =>
    congrArg (fun x => Quot.mk _ (⟨a.1, x⟩ : Σ m, (F m).space (n + 1)))
      ((F a.1).act_structMap n g t a.2)

/-- The map `F m ⟶ colimit F f` into the colimit of a sequence of naive `G`-spectra: a point of
`(F m)_n` goes to its class. -/
def colimitIncl (m : ℕ) : F m ⟶ colimit F f where
  hom :=
    { app := fun _ => ⟨fun x => Quot.mk _ ⟨m, x⟩, continuous_quot_mk.comp continuous_sigmaMk⟩
      app_base := fun n => quot_colimitRel_base F f n m
      app_structMap := fun _ _ _ => rfl }
  hom_act _ _ _ := rfl

end GSpectrum

namespace SymmetryType.Stabilization

section Extended

variable {n : ℕ} {H : Type} [Group H] [TopologicalSpace H] {S : SymmetryType n H}
  (T : S.Stabilization)

/-- The homomorphism `ρ̂_{n+k} : Ĥ_{n+k} → {±1} × O(n + k)`, as a continuous homomorphism. -/
def extendedRep (k : ℕ) : T.extendedGroup k →ₜ* ℤˣ × orthogonalGroup (Fin (n + k)) ℝ :=
  ⟨T.extendedHom k, T.continuous_extendedHom k⟩

/-- The homomorphism `î_{n+k} : Ĥ_{n+k} → Ĥ_{n+k+1}`, as a continuous homomorphism. -/
def extendedEmbedding (k : ℕ) : T.extendedGroup k →ₜ* T.extendedGroup (k + 1) :=
  ⟨T.extendedIncl k, T.continuous_extendedIncl k⟩

/-- The equivariant stabilisation map `Σᵐ MTH_m^β → Σᵐ⁺¹ MTH_{m+1}^β` of a stabilization of a
symmetry type, for `m = n + k`, between the equivariant Thom spectra of `ρ̂_m` and `ρ̂_{m+1}`:
the map `GSpectrum.madsenTillmannSuspensionIn.stabilization` of equivariant Thom spectra over
the map `BH_m^β → BH_{m+1}^β` induced by `î_m : Ĥ_m → Ĥ_{m+1}` and, on the universal bundles,
by `î_{m+1} : Ĥ_{m+1} → Ĥ_{m+2}`. On the `q`-th spaces it is
`[(e, s), A, v] ↦ [(î_{m+1} e, s), (e₀, A), (v, 0)]`, where `e₀` is the new coordinate vector. -/
noncomputable def equivariantSuspensionMap (k : ℕ) :
    GSpectrum.madsenTillmannSuspensionIn (T.extendedRep k) (T.extendedEmbedding k) ⟶
      GSpectrum.madsenTillmannSuspensionIn (T.extendedRep (k + 1))
        (T.extendedEmbedding (k + 1)) :=
  GSpectrum.madsenTillmannSuspensionIn.stabilization (ρ₁ := T.extendedRep k)
    (φ₁ := T.extendedEmbedding k) (ρ₂ := T.extendedRep (k + 1))
    (φ₂ := T.extendedEmbedding (k + 1)) (T.extendedIncl k) (T.extendedEmbedding (k + 1))
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)

end Extended

/-- The `ℤ/2`-equivariant suspended Madsen–Tillmann spectrum `Σᵐ MTH_m^β` of a stabilization
`(H_m, ρ_m, i_m)` of a symmetry type in dimension `n ≥ 1`, for `m = n + k`: the equivariant Thom
spectrum of `ℝᵐ - V_m^β` over `BH_m^β`. The involution `β` is that of the extension
`1 → H_m → Ĥ_m → {±1} → 1` of Freed–Hopkins (3.14): the group `Ĥ_m` is the extended symmetry
group `T.extendedGroup k`, the pullback (3.19) of `ρ_{m+3}` along `(ε, A) ↦ diag(A, ε I₃)`, with
`ρ̂_m = (ε, ρ₂) : Ĥ_m → {±1} × O(m)`, and `H_m` is the kernel of the sign `ε`, which is onto
because `m ≥ 1`.

It is the spectrum `GSpectrum.madsenTillmannSuspensionIn` of `ρ̂_m` and `î_m : Ĥ_m → Ĥ_{m+1}`: the
space `BH_m^β` is the orbit space of `EĤ_{m+1} × {±1}` under `Ĥ_m`, which acts on Milnor's
universal bundle of `Ĥ_{m+1}` through `î_m` and on the signs through `ε`. This is the orbit space
of `EĤ_{m+1}` under `H_m`, and the reflection, which translates the signs, is the action of the
elements of `Ĥ_m` outside `H_m` on it. The `q`-th space is the Thom space of the complement
bundle `Q_q` over the orbit space of `EĤ_{m+1} × {±1} × V_m(ℝ^{q+m})`. With this universal
bundle, `BH_m^β` is the sphere bundle of `V_{m+1}^β` over `BH_{m+1}^β`.

See more: freed-hopkins-reflection-positivity-invertible-phases p.57
See more: freed-hopkins-reflection-positivity-invertible-phases p.57
Convention: `n ≥ 1`, as the source takes where it uses the extension (3.14), which is split by a hyperplane reflection of `O_n` (§8.1.1, Definition 8.8, Corollary 7.33); in dimension `0` the group `Ĥ_0` of (3.19) need not be an extension of `H_0` by `{±1}`, as for `SO`. The dimension is `m = n + k`, and the universal bundle of `Ĥ_{m+1}` is used in place of that of `Ĥ_m`. -/
noncomputable abbrev equivariantMadsenTillmannSuspension {n : ℕ} [NeZero n] {H : Type} [Group H]
    [TopologicalSpace H] {S : SymmetryType n H} (T : S.Stabilization) (k : ℕ) :
    GSpectrum.{0} ℤˣ :=
  GSpectrum.madsenTillmannSuspensionIn (T.extendedRep k) (T.extendedEmbedding k)

variable {n : ℕ} [NeZero n] {H : Type} [Group H] [TopologicalSpace H] {S : SymmetryType n H}
  (T : S.Stabilization)

/-- The `ℤ/2`-equivariant stable Madsen–Tillmann spectrum `MTH^β` of a stabilization of a symmetry
type in dimension `n ≥ 1`: the colimit of the sequence
`Σⁿ MTH_n^β → Σⁿ⁺¹ MTH_{n+1}^β → Σⁿ⁺² MTH_{n+2}^β → ⋯` of equivariant stabilisation maps, the
equivariant lift of the sequence (7.6) of Freed–Hopkins, whose colimit is `MTH`. The `m`-th map
of the sequence is the map of equivariant Thom spectra over the map `BH_m^β → BH_{m+1}^β` that
the homomorphism `î_m : Ĥ_m → Ĥ_{m+1}` of the extended symmetry groups `T.extendedGroup`
induces; on the `q`-th spaces it is `[(e, s), A, v] ↦ [(î_{m+1} e, s), (e₀, A), (v, 0)]`, with
the new coordinate vector `e₀` put in front of the frame. The reflection of `MTH^β` is induced
by the reflections of the spectra `Σᵐ MTH_m^β`, which translate the sign `s`.

See more: freed-hopkins-reflection-positivity-invertible-phases p.57
See more: freed-hopkins-reflection-positivity-invertible-phases p.63
Convention: the lift of (7.6), which the source says exists, is the one the equivariant Thom construction gives for `î_m : Ĥ_m → Ĥ_{m+1}` over `A ↦ diag(1, A)`; the colimit is formed space by space. `n ≥ 1`, as where β is used (Prop. 3.30, §8.1.1): `Ĥ_0` need not extend `H_0` by `{±1}`. -/
noncomputable def equivariantMadsenTillmann : GSpectrum.{0} ℤˣ :=
  GSpectrum.colimit T.equivariantMadsenTillmannSuspension T.equivariantSuspensionMap

/-- The map `Σᵐ MTH_m^β → MTH^β` of a stabilization of a symmetry type, for `m = n + k`: the map
from the `m`-th spectrum of the sequence of equivariant stabilisation maps to the colimit of the
sequence, the equivariant form of the map `Σᵐ MTH_m → MTH` of the sequence (7.25) of
Freed–Hopkins. -/
noncomputable def toEquivariantMadsenTillmann (k : ℕ) :
    T.equivariantMadsenTillmannSuspension k ⟶ T.equivariantMadsenTillmann :=
  GSpectrum.colimitIncl T.equivariantMadsenTillmannSuspension T.equivariantSuspensionMap k

/-- The restriction map `[MTH^β, Y] → [Σᵐ MTH_m^β, Y]` of a stabilization of a symmetry type in
dimension `n ≥ 1`, for `m = n + k` and a `ℤ/2`-spectrum `Y`: a class of maps `MTH^β → Y` of
Borel `ℤ/2`-spectra is taken to its composite with the class of the map
`T.toEquivariantMadsenTillmann k : Σᵐ MTH_m^β → MTH^β` from the `m`-th spectrum of the sequence
of equivariant stabilisation maps to the colimit of the sequence. For the special orthogonal
groups, `n = 3`, `k = 0` and `Y = Σ⁴ Iℤ(1)^γ` it is the map (7.36) of Example 7.35 of
Freed–Hopkins.

See more: freed-hopkins-reflection-positivity-invertible-phases p.61
Convention: the classes are the morphisms of the homotopy category of Borel `ℤ/2`-spectra, and the map is given for every symmetry type, stage `m = n + k` and target `Y`; the source restricts from `MTH^β` to `Σⁿ MTH_n^β`, the stage `k = 0`. -/
noncomputable def equivariantRestriction (k : ℕ) (Y : GSpectrum.{0} ℤˣ) :
    ((GSpectrum.borelWeakEquivalences ℤˣ).Q.obj T.equivariantMadsenTillmann ⟶
        (GSpectrum.borelWeakEquivalences ℤˣ).Q.obj Y) →
      ((GSpectrum.borelWeakEquivalences ℤˣ).Q.obj (T.equivariantMadsenTillmannSuspension k) ⟶
        (GSpectrum.borelWeakEquivalences ℤˣ).Q.obj Y) :=
  fun φ => (GSpectrum.borelWeakEquivalences ℤˣ).Q.map (T.toEquivariantMadsenTillmann k) ≫ φ

/-- The equivariant Pontryagin–Thom collapse `Σᵐ (BH_{m+1}^β)₊ → Σᵐ MTH_m^β` of the universal
family of `H_m`-spheres of a stabilization of a symmetry type, for `m = n + k`: the map
`GSpectrum.sphereFamily` of the homomorphism `î_m : Ĥ_m → Ĥ_{m+1}`, for which
`Ĥ_{m+1} / î_m Ĥ_m` is the unit sphere of `ℝ^{m+1}`. -/
noncomputable def sphereFamily (k : ℕ) :
    reflectionSpectrum (sign (T.extendedRep (k + 1))) (rotation (T.extendedRep (k + 1)))
      (MonoidHom.id (T.extendedGroup (k + 1))) false (n + k) ⟶
        T.equivariantMadsenTillmannSuspension k :=
  GSpectrum.sphereFamily (T.extendedRep k) (T.extendedRep (k + 1)) (T.extendedEmbedding k)
    (T.isSphereQuotient_extendedIncl k) (fun _ => rfl) (T.surjective_sign_extendedHom_succ k)

end SymmetryType.Stabilization
