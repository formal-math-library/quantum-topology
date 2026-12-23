import Canon.Lemmas.ComplementaryLemmas.SymmetricModule.Glue
import Canon.Lemmas.ComplementaryLemmas.SymmetricPairing.SphereUnit

/-!
# Glued nullhomotopies in the sphere spectrum

For the sphere spectrum, `f = h = 1` and the basepoint `g : S⁰ → S¹`, the constant nullhomotopy of
`f·g` and the nullhomotopy of `g·h` that runs through the circle give the unit `1 ∈ π̂_0 𝕊`.

## Main results

* `ComplementaryLemmas.SymmetricModule.cls_bracketLoop_sphere`
-/

open CategoryTheory OnePoint SymmetricRingSpectrum SymmetricSpectrum
open scoped unitInterval

noncomputable section

universe u

namespace ComplementaryLemmas.SymmetricModule

/-- The naive class of a nullhomotopic map is zero. -/
theorem cls_eq_zero_of_nullhomotopy {X : SymmetricSpectrum.{u}} {k : ℤ} {d n : ℕ}
    (h : (d : ℤ) = k + n) {f : GenLoop (Fin d) (X.X n) (X.base n)} (H : Nullhomotopy f) :
    (LoopRep.mk n d h f).cls = 0 :=
  (LoopRep.cls_eq_of_homotopic ⟨GenLoop.const, ⟨H⟩, rfl⟩).trans
    ((LoopRep.cls_stab _ 1).symm.trans (LoopRep.cls_eq_zero _ (Nat.succ_pos d)
      (LoopRep.stab_loop_eq _ (fun _ => rfl) 1)))

/-- The sphere spectrum as a module over itself. -/
abbrev sphereModule : sphereSpectrum.RightModule := sphereSpectrum.toRightModule

/-- The unit of the sphere spectrum. -/
abbrev unitPoint : sphereSpectrum.R 0 := sphereSpectrum.ι₀ ((0 : Fin 0 → ℝ) : sphere 0)

/-- The circle `I/∂I → S¹`. -/
def circle : GenLoop (Fin 1) (sphereSpectrum.R 1) (sphereSpectrum.base 1) :=
  ((unitLoop sphereSpectrum).stab 1).loop

/-- The basepoint `S⁰ → S¹`. -/
abbrev point : GenLoop (Fin 0) (sphereSpectrum.R 1) (sphereSpectrum.base 1) := GenLoop.const

/-- The constant nullhomotopy of the product of the unit and the basepoint `S⁰ → S¹`. -/
def constNullhomotopy :
    Nullhomotopy (loopProduct sphereModule rfl rfl (unitLoop sphereSpectrum).loop point) :=
  (ContinuousMap.HomotopyRel.refl _ _).cast rfl (ContinuousMap.ext fun _ =>
    sphereSpectrum.μ_base_right 0 1 1 rfl unitPoint)

/-- The nullhomotopy of the product of the basepoint `S⁰ → S¹` and the unit that runs through the
circle. -/
def circleNullhomotopy :
    Nullhomotopy (loopProduct sphereModule rfl rfl point (unitLoop sphereSpectrum).loop) where
  toFun s := circle fun _ => s.1
  continuous_toFun := circle.1.continuous.comp (by fun_prop)
  map_zero_left _ := (circle.2 _ ⟨0, .inl rfl⟩).trans
    (sphereSpectrum.μ_base_left 1 0 1 rfl unitPoint).symm
  map_one_left _ := circle.2 _ ⟨0, .inr rfl⟩
  prop' _ _ h := h.choose.elim0

/-- **A value in the sphere spectrum:** the constant nullhomotopy and the one that runs through the
circle give the unit. -/
theorem cls_bracketLoop_sphere :
    (LoopRep.mk (X := sphereModule.toSymmetricSpectrum) (k := 0) 1 1 rfl
      (bracketLoop constNullhomotopy circleNullhomotopy)).cls = ringOne sphereSpectrum := by
  let P := (unitLoop sphereSpectrum).stab 1
  have h₀ : (P.withLoop GenLoop.const).cls = 0 := LoopRep.cls_eq_zero _ Nat.one_pos fun _ => rfl
  have h₁ : (P.withLoop (GenLoop.transAt (0 : Fin 1) GenLoop.const circle)).cls =
      ringOne sphereSpectrum := by
    refine ((P.withLoop GenLoop.const).cls_transAt circle (0 : Fin 1)).trans ?_
    rw [h₀, zero_add]
    exact LoopRep.cls_stab _ 1
  refine Eq.trans (congrArg (fun q => (P.withLoop q).cls) (GenLoop.ext _ _ fun t => ?_)) h₁
  have ht : GenLoop.transAt (0 : Fin 1) GenLoop.const circle t =
      if (t 0 : ℝ) ≤ 1 / 2 then sphereSpectrum.base 1 else
        circle (Function.update t 0 (Set.projIcc 0 1 zero_le_one (2 * t 0 - 1))) := rfl
  refine (glueNullhomotopies_apply _ _ t).trans (Eq.trans ?_ ht.symm)
  split_ifs with h
  · exact (congrArg (sphereSpectrum.μ 1 0 1 rfl · unitPoint)
      (sphereSpectrum.μ_base_right 0 1 1 rfl unitPoint)).trans
        (sphereSpectrum.μ_base_left 1 0 1 rfl unitPoint)
  · refine (sphereSpectrum.μ_unit_left 1 (circle _)).trans (congrArg circle (funext fun i => ?_))
    obtain rfl := Subsingleton.elim i 0
    exact (Set.projIcc_of_mem zero_le_one _).symm.trans
      (Function.update_self (β := fun _ => I) _ _ t).symm

end ComplementaryLemmas.SymmetricModule
