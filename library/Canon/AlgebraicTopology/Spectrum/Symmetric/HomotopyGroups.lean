import Canon.AlgebraicTopology.Spectrum.Symmetric.Simplicial
import Mathlib.Algebra.Category.Grp.Colimits
import Mathlib.CategoryTheory.Functor.OfSequence
import Mathlib.Topology.Homotopy.HomotopyGroup

open CategoryTheory Limits OnePoint

noncomputable section

universe u

namespace SymmetricSpectrum

/-- The circle coordinate `c : I → S¹`, `t ↦` the preferred homeomorphism `Δ¹/∂Δ¹ ≅ S¹` of (0.1)
at `(t, 1 - t)`, i.e. `t/(1-t) - (1-t)/t`; it sends both endpoints to `∞` (carried with it).
The code reverses `t` by `unitInterval.symm` because Mathlib's `stdSimplexHomeomorphUnitInterval`
reads the coordinate `p 1`: the net point of `Δ¹` is `(t, 1 - t)`. So `c` is strictly increasing
on `(0, 1)` for the order of `ℝ ≅ (Fin 1 → ℝ)` inside `S¹ = OnePoint (Fin 1 → ℝ)`, and it descends
to a homeomorphism `I/∂I ≅ S¹`. Not claimed: a degree in the homological sense.
Auxiliary: p. 11 prints no map `I → S¹`, no model of `π_d` and no orientation at (1.7);
`h(x, y) = x/y - y/x` is printed on p. 35; this coordinate is the library's bridge.
See more: Schwede, Symmetric spectra, p. 11, unnumbered, formula (1.7).
Catalogue: ht-def-naive-homotopy-groups. -/
def circleCoord : {c : C(unitInterval, sphere 1) // c 0 = ∞ ∧ c 1 = ∞} :=
  ⟨⟨fun t => circleToSphere (stdSimplexHomeomorphUnitInterval.symm (unitInterval.symm t)),
    circleHomeomorph.continuous.comp (continuous_quotient_mk'.comp
      (stdSimplexHomeomorphUnitInterval.symm.continuous.comp unitInterval.continuous_symm))⟩,
    by refine dif_neg fun h => ?_; exact absurd (h.1 : (0 : ℝ) < 1 - (1 - 0)) (by norm_num),
    by refine dif_neg fun h => ?_; exact absurd (h.2 : (0 : ℝ) < 1 - 1) (by norm_num)⟩

section Stabilization

variable {Y : ℕ → Type u} [∀ n, TopologicalSpace (Y n)] (y : ∀ n, Y n)
  (s : ∀ n, Y n → sphere 1 → Y (n + 1))
  (hs : ∀ n, Topology.KContinuous.{u} fun q : Y n × sphere 1 => s n q.1 q.2)
  (hy : ∀ n t, s n (y n) t = y (n + 1)) (hi : ∀ n x, s n x ∞ = y (n + 1))
include hs hy hi

/-- The stabilization `σₑ ∘ (p ∧ S¹)` of a cube `p : (Iᵈ, ∂) → (Yₑ, *)`:
`t ↦ σₑ(p(t₁, …, t_d), c(t_{d+1}))`, for a sequence of spaces `Yₙ` with based `σₙ : Yₙ ∧ S¹ → Yₙ₊₁`.
See more: Schwede, Symmetric spectra, p. 11, unnumbered, formula (1.7).
Catalogue: ht-def-naive-homotopy-groups. -/
def stabilizationLoop {d e : ℕ} (p : GenLoop (Fin d) (Y e) (y e)) :
    GenLoop (Fin (d + 1)) (Y (e + 1)) (y (e + 1)) :=
  ⟨⟨fun t => s e (p (Fin.init t)) (circleCoord.1 (t (Fin.last d))), by
    have hg : Continuous fun z : Fin (d + 1) → unitInterval =>
        (p.1 fun i => z (Fin.castSucc i), circleCoord.1 (z (Fin.last d))) :=
      (p.1.continuous.comp (continuous_pi fun i => continuous_apply (Fin.castSucc i))).prodMk
        (circleCoord.1.continuous.comp (continuous_apply (Fin.last d)))
    exact (hs e (i := CompHaus.of (ULift.{u} (Fin (d + 1) → unitInterval)))
      ⟨_, hg.comp continuous_uliftDown⟩).comp continuous_uliftUp⟩,
   fun t ht => by
    obtain ⟨i, hti⟩ := ht
    cases i using Fin.lastCases with
    | last => exact (congrArg (s e _) (by rcases hti with h | h <;>
        simp only [h, circleCoord.2.1, circleCoord.2.2])).trans (hi e _)
    | cast j => exact (congrArg (s e · _) (p.2 (Fin.init t) ⟨j, hti⟩)).trans (hy e _)⟩

/-- The stabilization map `ι : π_d(Yₑ) → π_{d+1}(Yₑ₊₁)`, `[p] ↦ [σₑ ∘ (p ∧ S¹)]`; a homotopy
`H` relative to `∂Iᵈ` goes to `(r, t) ↦ σₑ(H(r, t₁, …, t_d), c(t_{d+1}))`.
Cube model: `π_d` is Mathlib's `HomotopyGroup` on cubes `(Iᵈ, ∂Iᵈ)`; the suspension coordinate is
the LAST cube coordinate (the right factor of `Yₑ ∧ S¹`, as printed), and `c = circleCoord` is the
circle coordinate of (0.1). With `φ_d = c ∧ ⋯ ∧ c : Iᵈ → Sᵈ` through `sphereSmash`, new coordinate
last, `ι` sends the cube `f ∘ φ_d` of a based `f : Sᵈ → Yₑ` to the cube of `σₑ ∘ (f ∧ S¹)`.
For `d ≥ 1`, `f ↦ f ∘ φ_d` is a bijection from based homotopy classes `Sᵈ → Yₑ` onto `π_d`.
Not claimed: that bijection at `d = 0`.
See more: Schwede, Symmetric spectra, p. 11, unnumbered, formula (1.7).
Catalogue: ht-def-naive-homotopy-groups. -/
def stabilization (d e : ℕ) :
    HomotopyGroup (Fin d) (Y e) (y e) → HomotopyGroup (Fin (d + 1)) (Y (e + 1)) (y (e + 1)) :=
  Quotient.map (stabilizationLoop y s hs hy hi) fun p q h => by
    obtain ⟨H⟩ := h
    exact Nonempty.intro
      { toFun := fun r => s e (H (r.1, Fin.init r.2)) (circleCoord.1 (r.2 (Fin.last d)))
        continuous_toFun := by
          have hg : Continuous fun r : unitInterval × (Fin (d + 1) → unitInterval) =>
              (H (r.1, fun i => r.2 (Fin.castSucc i)), circleCoord.1 (r.2 (Fin.last d))) :=
            (H.toHomotopy.continuous.comp (continuous_fst.prodMk (continuous_pi fun i =>
              (continuous_apply (Fin.castSucc i)).comp continuous_snd))).prodMk
              (circleCoord.1.continuous.comp ((continuous_apply (Fin.last d)).comp continuous_snd))
          exact (hs e (i := CompHaus.of (ULift.{u} (unitInterval × (Fin (d + 1) → unitInterval))))
            ⟨_, hg.comp continuous_uliftDown⟩).comp continuous_uliftUp
        map_zero_left := fun t =>
          congrArg (fun z => s e z (circleCoord.1 (t (Fin.last d)))) (H.apply_zero _)
        map_one_left := fun t =>
          congrArg (fun z => s e z (circleCoord.1 (t (Fin.last d)))) (H.apply_one _)
        prop' := fun r t ht => ((stabilizationLoop y s hs hy hi ⟨H.toHomotopy.curry r,
          fun x hx => (H.eq_fst r hx).trans (p.2 x hx)⟩).2 t ht).trans
            ((stabilizationLoop y s hs hy hi p).2 t ht).symm }

/-- `ι` as a homomorphism `π_{d+2}(Yₑ) → π_{d+3}(Yₑ₊₁)`: both products are concatenation in the
first cube coordinate, which `ι` leaves alone.
See more: Schwede, Symmetric spectra, p. 11, unnumbered, formula (1.7).
Catalogue: ht-def-naive-homotopy-groups. -/
def stabilizationHom (d e : ℕ) : HomotopyGroup (Fin (d + 2)) (Y e) (y e) →*
    HomotopyGroup (Fin (d + 2 + 1)) (Y (e + 1)) (y (e + 1)) where
  toFun := stabilization y s hs hy hi (d + 2) e
  map_one' := congrArg (fun l => (⟦l⟧ : HomotopyGroup (Fin (d + 2 + 1)) (Y (e + 1)) (y (e + 1))))
    (GenLoop.ext _ _ fun t => hy e _)
  map_mul' := by
    rintro ⟨p⟩ ⟨q⟩
    refine (congrArg (stabilization y s hs hy hi (d + 2) e) (HomotopyGroup.mul_spec (i := 0))).trans
      ((congrArg (fun l => (⟦l⟧ : HomotopyGroup (Fin (d + 2 + 1)) (Y (e + 1)) (y (e + 1))))
        (GenLoop.ext _ _ fun t => ?_)).trans (HomotopyGroup.mul_spec (i := Fin.castSucc 0)).symm)
    show s e (GenLoop.transAt 0 q p (Fin.init t)) (circleCoord.1 (t (Fin.last _))) = _
    rw [GenLoop.transAt, GenLoop.transAt, GenLoop.coe_copy, GenLoop.coe_copy]
    simp only [Fin.init]
    by_cases h : (t (Fin.castSucc 0) : ℝ) ≤ 1 / 2
    · refine (congrArg (fun z => s e z (circleCoord.1 (t (Fin.last _)))) (if_pos h)).trans ?_
      rw [if_pos h]
      show _ = s e (q (Fin.init (Function.update t (Fin.castSucc 0) _)))
        (circleCoord.1 (Function.update t (Fin.castSucc 0) _ (Fin.last _)))
      rw [Fin.init_update_castSucc,
        Function.update_of_ne (Fin.castSucc_lt_last (0 : Fin (d + 2))).ne']
    · refine (congrArg (fun z => s e z (circleCoord.1 (t (Fin.last _)))) (if_neg h)).trans ?_
      rw [if_neg h]
      show _ = s e (p (Fin.init (Function.update t (Fin.castSucc 0) _)))
        (circleCoord.1 (Function.update t (Fin.castSucc 0) _ (Fin.last _)))
      rw [Fin.init_update_castSucc,
        Function.update_of_ne (Fin.castSucc_lt_last (0 : Fin (d + 2))).ne']

/-- The sequence `j ↦ π_{k+n} Yₙ`, `n = (-k)₊ + j + 2` (so `k + n = k₊ + j + 2`), with the
stabilization homomorphisms `ι`, as a functor `ℕ ⥤ Ab`.
See more: Schwede, Symmetric spectra, p. 11, unnumbered, formula (1.7).
Catalogue: ht-def-naive-homotopy-groups. -/
def naiveLevelsOf (k : ℤ) : ℕ ⥤ AddCommGrpCat.{u} :=
  Functor.ofSequence (X := fun j => AddCommGrpCat.of
      (Additive (HomotopyGroup (Fin (k.toNat + j + 2)) (Y ((-k).toNat + j + 2)) (y _))))
    fun j => AddCommGrpCat.ofHom
      (stabilizationHom y s hs hy hi (k.toNat + j) ((-k).toNat + j + 2)).toAdditive

end Stabilization

/-- The sequence `j ↦ π_{k+n} Xₙ`, `n = (-k)₊ + j + 2`, of a symmetric spectrum of spaces.
See more: Schwede, Symmetric spectra, p. 11, unnumbered, formula (1.7).
Catalogue: ht-def-naive-homotopy-groups. -/
def naiveLevels (X : SymmetricSpectrum.{u}) (k : ℤ) : ℕ ⥤ AddCommGrpCat.{u} :=
  naiveLevelsOf X.base X.σ X.kcont_σ X.σ_base X.σ_infty k

/-- The naive homotopy group `π̂_k X = colim_n π_{k+n} Xₙ` (`k ∈ ℤ`), colimit along `ι`.
See more: Schwede, Symmetric spectra, p. 11, unnumbered, formula (1.7).
Catalogue: ht-def-naive-homotopy-groups. -/
def naiveHomotopyGroup (X : SymmetricSpectrum.{u}) (k : ℤ) : AddCommGrpCat.{u} :=
  colimit (X.naiveLevels k)

/-- The class in `π̂_k X` of `x ∈ π_d(Xₑ)` with `d = k + e` and `e ≥ (-k)₊ + 2`.
See more: Schwede, Symmetric spectra, p. 11, unnumbered, formula (1.7).
Catalogue: ht-def-naive-homotopy-groups. -/
def naiveClass (X : SymmetricSpectrum.{u}) (k : ℤ) {d e : ℕ} (hd : (d : ℤ) = k + e)
    (he : (-k).toNat + 2 ≤ e) (x : HomotopyGroup (Fin d) (X.X e) (X.base e)) :
    X.naiveHomotopyGroup k :=
  colimit.ι (X.naiveLevels k) (e - ((-k).toNat + 2)) (Additive.ofMul (cast (by
    obtain ⟨j, rfl⟩ : ∃ j, e = (-k).toNat + 2 + j := ⟨e - ((-k).toNat + 2), by omega⟩
    obtain rfl : d = k.toNat + j + 2 := by omega
    rw [Nat.add_sub_cancel_left, show (-k).toNat + 2 + j = (-k).toNat + j + 2 by omega]
    try rfl) x))

/-- The sequence `j ↦ π_{l+m}(Sᵐ)`, `m = (-l)₊ + j + 2`, with `ι` from `Sᵐ ∧ S¹ ≅ Sᵐ⁺¹`.
See more: Schwede, Symmetric spectra, Example 1.11.
Catalogue: ht-con-module-structure-of-x-over-the-stable-homotopy-ring-s. -/
def stableStemLevels (l : ℤ) : ℕ ⥤ AddCommGrpCat.{0} :=
  naiveLevelsOf (Y := sphere) (fun _ => ∞) (fun n x t => sphereSmash n 1 (x, t))
    (fun n => Continuous.continuousGeneratedBy (sphereSmash n 1).continuous) (fun _ _ => rfl)
    (fun _ x => by cases x <;> rfl) l

/-- The stable stem `πˢ_l = π̂_l 𝕊 = colim_m π_{l+m}(Sᵐ)`.
See more: Schwede, Symmetric spectra, Example 1.11.
Catalogue: ht-con-module-structure-of-x-over-the-stable-homotopy-ring-s. -/
def stableStem (l : ℤ) : AddCommGrpCat.{0} := colimit (stableStemLevels l)

end SymmetricSpectrum

namespace SSet.SymmetricSpectrum

/-- A geometric realization `|Y|` of a symmetric spectrum `Y` of simplicial sets: a symmetric
spectrum `|Y|` of spaces with homeomorphisms `|Yₙ| ≅ |Y|ₙ` whose adjoints `Yₙ → S|Y|ₙ` (unit,
then `S` of the homeomorphism) form a morphism `Y → S(|Y|)`; this fixes `|Y|` up to unique
isomorphism.
See more: Schwede, Symmetric spectra, §3.1, prose.
Catalogue: ht-def-homotopy-groups-of-a-symmetric-spectrum. -/
structure Realization (Y : SSet.SymmetricSpectrum.{u}) where
  /-- The spectrum `|Y|`. -/
  spectrum : _root_.SymmetricSpectrum.{u}
  /-- `|Yₙ| ≅ |Y|ₙ`. -/
  levelHomeo (n : ℕ) : SSet.toTop.obj (Y.X n) ≃ₜ spectrum.X n
  /-- The adjoint `Y → S(|Y|)`, a morphism of symmetric spectra. -/
  unit : SSet.SymmetricSpectrum.Hom Y (_root_.SymmetricSpectrum.sing spectrum)
  /-- Its levels are the unit of `|−| ⊣ S` followed by `S` of `levelHomeo`. -/
  unit_app (n : ℕ) : unit.app n = sSetTopAdj.unit.app (Y.X n) ≫ TopCat.toSSet.map
    (TopCat.ofHom (levelHomeo n : C(SSet.toTop.obj (Y.X n), spectrum.X n)))

/-- The homotopy groups `π_k Y = π̂_k |Y|` of a symmetric spectrum of simplicial sets.
See more: Schwede, Symmetric spectra, §3.1, prose.
Catalogue: ht-def-homotopy-groups-of-a-symmetric-spectrum. -/
def Realization.homotopyGroup {Y : SSet.SymmetricSpectrum.{u}} (R : Y.Realization) (k : ℤ) :
    AddCommGrpCat.{u} :=
  R.spectrum.naiveHomotopyGroup k

end SSet.SymmetricSpectrum
