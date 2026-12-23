import Canon.AlgebraicGeometry.IndScheme.LoopSpace
import Mathlib.Data.ZMod.Basic

noncomputable section

open AlgebraicGeometry

namespace LoopSpaceWidening.HorizontalSections

section General

variable {k : Type} [CommRing k] {R : Type} [CommRing R] [Algebra k R]

/-- The base change `K → R((t))` is a horizontal section of `Spec K → Spec K` (with `d/dt`), over
any commutative `k`.

See more: beilinson-drinfeld-hitchin, §3.7.3, unnumbered.
Catalogue: rt-con-ind-scheme-horizontal-sections-s-algebra-k. -/
theorem baseChange_mem :
    LaurentSeries.baseChangeAlgHom k R ∈
      horizontalSections k (LaurentSeries k) (AlgHom.id k _)
        (LaurentSeries.derivative k).toAddMonoidHom R := by
  refine ⟨AlgHom.comp_id _, fun v => ?_⟩
  ext n
  change ((LaurentSeries.derivative k v).map (algebraMap k R)).coeff n =
    (LaurentSeries.derivative R (v.map (algebraMap k R))).coeff n
  simp [HahnSeries.map_coeff]

/-- `Spec K` has exactly one horizontal section over itself at every `R`, over any `k`.

See more: beilinson-drinfeld-hitchin, §3.7.3, unnumbered.
Catalogue: rt-con-ind-scheme-horizontal-sections-s-algebra-k. -/
theorem eq_baseChange_of_mem (φ : LaurentSeries k →ₐ[k] LaurentSeries R)
    (hφ : φ ∈ horizontalSections k (LaurentSeries k) (AlgHom.id k _)
      (LaurentSeries.derivative k).toAddMonoidHom R) :
    φ = LaurentSeries.baseChangeAlgHom k R :=
  (AlgHom.comp_id φ).symm.trans hφ.1

/-- For `V = K` with `d/dt`, over any `k`, `F` is the point functor, so `A_K = k`.

See more: beilinson-drinfeld-hitchin, §3.7.3, unnumbered.
Catalogue: rt-con-ind-scheme-horizontal-sections-s-algebra-k. -/
theorem functions_self :
    horizontalSectionsFunctions k (LaurentSeries k) (AlgHom.id k _)
      (LaurentSeries.derivative k).toAddMonoidHom = ⊥ := by
  refine eq_bot_iff.2 fun f hf => Algebra.mem_bot.2 ?_
  have hself (R : Type) [CommRing R] [Algebra k R] : LaurentSeries.baseChangeAlgHom k R ∈
      horizontalSections k (LaurentSeries k) (AlgHom.id k _)
        (LaurentSeries.derivative k).toAddMonoidHom R :=
    baseChange_mem
  refine ⟨f (CommAlgCat.of k k) ⟨_, hself k⟩, funext fun R => funext fun φ => ?_⟩
  have e : φ = (horizontalSectionsFunctor k (LaurentSeries k) (AlgHom.id k _)
      (LaurentSeries.derivative k).toAddMonoidHom).map
        (CommAlgCat.ofHom (Algebra.ofId k R) : CommAlgCat.of k k ⟶ R) ⟨_, hself k⟩ :=
    Subtype.ext ((eq_baseChange_of_mem _ φ.2).trans
      (eq_baseChange_of_mem _ (Subtype.property _)).symm)
  rw [e, ← hf (CommAlgCat.of k k) R]
  rfl

end General

/-- Fact (1), `horizontalSections` at the instance: over `k = 𝔽₂`, the base change
`𝔽₂((t)) → R((t))`, `R = 𝔽₂`, is a horizontal section of `Spec K → Spec K` with `d/dt`.
See more: beilinson-drinfeld-hitchin, §3.7.3, unnumbered.
Catalogue: rt-con-ind-scheme-horizontal-sections-s-algebra-k. -/
theorem baseChange_mem_zmod_two :
    LaurentSeries.baseChangeAlgHom (ZMod 2) (ZMod 2) ∈
      horizontalSections (ZMod 2) (LaurentSeries (ZMod 2)) (AlgHom.id (ZMod 2) _)
        (LaurentSeries.derivative (ZMod 2)).toAddMonoidHom (ZMod 2) :=
  baseChange_mem

/-- Fact (1), `horizontalSectionsFunctor` at the instance: over `k = 𝔽₂`, `F(ψ)` for the map
`ψ : 𝔽₂ → 𝔽₂[X]` sends the base-change section to the base-change section.
See more: beilinson-drinfeld-hitchin, §3.7.3, unnumbered.
Catalogue: rt-con-ind-scheme-horizontal-sections-s-algebra-k. -/
theorem functor_map_baseChange_zmod_two :
    ((horizontalSectionsFunctor (ZMod 2) (LaurentSeries (ZMod 2)) (AlgHom.id (ZMod 2) _)
      (LaurentSeries.derivative (ZMod 2)).toAddMonoidHom).map
        (CommAlgCat.ofHom (Algebra.ofId (ZMod 2) (Polynomial (ZMod 2))) :
          CommAlgCat.of (ZMod 2) (ZMod 2) ⟶ CommAlgCat.of (ZMod 2) (Polynomial (ZMod 2)))
        ⟨_, baseChange_mem⟩).1 =
      LaurentSeries.baseChangeAlgHom (ZMod 2) (Polynomial (ZMod 2)) := by
  refine AlgHom.ext fun f => ?_
  ext n : 2
  change (Algebra.ofId (ZMod 2) (Polynomial (ZMod 2)))
      ((f.map (algebraMap (ZMod 2) (ZMod 2))).coeff n) =
    (f.map (algebraMap (ZMod 2) (Polynomial (ZMod 2)))).coeff n
  simp only [HahnSeries.map_coeff, AlgHom.commutes]

/-- Fact (1), `horizontalSectionsFunctions` at the instance: over `k = 𝔽₂`, for `V = K` with
`d/dt`, the ring `A_K` of functions on `S` is `𝔽₂`, the constants.
See more: beilinson-drinfeld-hitchin, §3.7.3, unnumbered.
Catalogue: rt-con-ind-scheme-horizontal-sections-s-algebra-k. -/
theorem functions_self_zmod_two :
    horizontalSectionsFunctions (ZMod 2) (LaurentSeries (ZMod 2)) (AlgHom.id (ZMod 2) _)
      (LaurentSeries.derivative (ZMod 2)).toAddMonoidHom = ⊥ :=
  functions_self

/-- Fact (2), the dropped assumption fails at the instance: `𝔽₂` is not of characteristic zero.
See more: beilinson-drinfeld-hitchin, §3.7.3, unnumbered.
Catalogue: rt-con-ind-scheme-horizontal-sections-s-algebra-k. -/
theorem not_charZero_zmod_two : ¬ CharZero (ZMod 2) := by
  intro h
  have h2 : ((2 : ℕ) : ZMod 2) = ((0 : ℕ) : ZMod 2) := by decide
  exact absurd (Nat.cast_injective h2) (by decide)

/-- What the width costs at the instance: over `𝔽₂` the non-constant `t²` is `d/dt`-flat, so a
`d/dt`-flat value need not be constant, as it must over a field of characteristic zero.
See more: beilinson-drinfeld-hitchin, §3.7.3, unnumbered.
Catalogue: rt-con-ind-scheme-horizontal-sections-s-algebra-k. -/
theorem derivative_sq_zmod_two :
    LaurentSeries.derivative (ZMod 2) (HahnSeries.single (2 : ℤ) (1 : ZMod 2)) = 0 := by
  rw [LaurentSeries.derivative_apply, LaurentSeries.hasseDeriv_single, Ring.choose_one_right]
  have h : (2 : ℤ) • (1 : ZMod 2) = 0 := by decide
  rw [h, map_zero]

end LoopSpaceWidening.HorizontalSections
