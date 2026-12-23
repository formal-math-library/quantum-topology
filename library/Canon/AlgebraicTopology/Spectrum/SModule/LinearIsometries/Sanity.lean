import Canon.AlgebraicTopology.Spectrum.SModule.LinearIsometries
import Canon.Models.BasedSetSmash

universe u v

noncomputable section

namespace CoordinateFree

open CategoryTheory

/-- `ι₂(3) = (0, 3)` in `ℝ²`: the second coordinate is `3`, the first `0`. -/
theorem secondSummandIsometry_real_three :
    (secondSummandIsometry (U := ℝ) 3).ofLp 1 = 3 ∧
      (secondSummandIsometry (U := ℝ) 3).ofLp 0 = 0 := by
  have e : ∀ u : ℝ, secondSummandIsometry u = PiLp.single 2 (β := fun _ : Fin 2 => ℝ) 1 u :=
    fun _ => rfl
  simp [e]

/-- Near miss refused: `ι₂(1)` is not `(1, 0)`, the first-summand reading of `λ`. -/
theorem secondSummandIsometry_ne_first :
    secondSummandIsometry (U := ℝ) 1 ≠ PiLp.single 2 (β := fun _ : Fin 2 => ℝ) 0 1 := by
  have e : ∀ u : ℝ, secondSummandIsometry u = PiLp.single 2 (β := fun _ : Fin 2 => ℝ) 1 u :=
    fun _ => rfl
  intro h
  have := congrArg (fun x : PiLp 2 (fun _ : Fin 2 => ℝ) => x.ofLp 0) h
  simp [e] at this

variable {U : Type u} [NormedAddCommGroup U] [InnerProductSpace ℝ U]

/-- `ι₂(u)` is orthogonal to every `ι₁(w) = (w, 0)`. -/
theorem inner_secondSummandIsometry_first (u w : U) :
    inner ℝ (secondSummandIsometry u) (PiLp.single 2 (β := fun _ : Fin 2 => U) 0 w) = 0 := by
  have e : secondSummandIsometry u = PiLp.single 2 (β := fun _ : Fin 2 => U) 1 u := rfl
  simp [e, PiLp.inner_apply, Fin.sum_univ_two]

/-- The level `{0}` has dimension `0`. -/
theorem finrank_zeroLevel : Module.finrank ℝ (IndexingSet.zeroLevel (U := U)).1 = 0 := by
  change Module.finrank ℝ (⊥ : Submodule ℝ U) = 0
  exact finrank_bot ℝ U

/-- `g ∘ ι₂` is `g` on the vectors `(0, u)`. -/
theorem restrictSecond_apply (g : LinearIsometrySpace (PiLp 2 fun _ : Fin 2 => U) U) (u : U) :
    g.restrictSecond u = g (PiLp.single 2 (β := fun _ : Fin 2 => U) 1 u) := by
  simp [LinearIsometrySpace.restrictSecond, secondSummandIsometry]
  rfl

section Abstract

variable {𝕄 : Monad (Spectrum.{u, v} (IndexingSet.univ : IndexingSet U))} (L : LSmashStructure 𝕄)

/-- The unit map of `M ∧_S N` is `(λ_M ∧ 1_N) ∘ α⁻¹`, an isomorphism. -/
theorem LSmashStructure.SModule.unitMap_smash (M N : L.SModule) :
    L.unitMap.app (SModule.smash L M N).obj =
      inv (L.assoc L.sphere M.obj N.obj).hom ≫ (L.smash.map (L.unitMap.app M.obj)).app N.obj ∧
    IsIso (L.unitMap.app (SModule.smash L M N).obj) := by
  refine ⟨?_, (SModule.smash L M N).property⟩
  rw [← L.unitMap_assoc M.obj N.obj, IsIso.inv_hom_id_assoc]
  rfl

/-- Proposition II.1.2: `S ∧_𝕃 N` is an S-module for every `𝕃`-spectrum `N` once `λ_S` is
invertible; in particular `F_S(M, N)` is an S-module. -/
theorem LSmashStructure.SModule.isSModule_functionSpectrum (hS : L.IsSModule L.sphere)
    (M N : L.SModule) : L.IsSModule (SModule.functionSpectrum L M N) :=
  L.isSModule_smash hS _

/-- The unit map of `M ∧_S N`, an object of the standing full subcategory `𝓜_S`, has inverse
`α ∘ (λ_M⁻¹ ∧ 1)`. -/
theorem LSmashStructure.SModule.inv_unitMap_smash (M N : L.SModule) :
    haveI : IsIso (L.unitMap.app M.obj) := M.property
    haveI : IsIso (L.unitMap.app (SModule.smash L M N).obj) := (SModule.smash L M N).property
    inv (L.unitMap.app (SModule.smash L M N).obj) =
      (L.smash.map (inv (L.unitMap.app M.obj))).app N.obj ≫ (L.assoc L.sphere M.obj N.obj).hom := by
  have : IsIso (L.unitMap.app M.obj) := M.property
  have : IsIso (L.unitMap.app (SModule.smash L M N).obj) := (SModule.smash L M N).property
  have h2 : (inv (L.assoc L.sphere M.obj N.obj).hom ≫
      (L.smash.map (L.unitMap.app M.obj)).app N.obj) ≫
      ((L.smash.map (inv (L.unitMap.app M.obj))).app N.obj ≫
        (L.assoc L.sphere M.obj N.obj).hom) = 𝟙 _ := by
    rw [Category.assoc, ← Category.assoc ((L.smash.map (L.unitMap.app M.obj)).app N.obj),
      ← NatTrans.comp_app, ← CategoryTheory.Functor.map_comp, IsIso.hom_inv_id,
      CategoryTheory.Functor.map_id,
      NatTrans.id_app, Category.id_comp, IsIso.inv_hom_id]
  apply IsIso.inv_eq_of_hom_inv_id
  rw [(LSmashStructure.SModule.unitMap_smash L M N).1]
  exact h2

end Abstract

/-- At the based-set model of an `LSmashStructure` (`ℝ⁰`, based sets, `S = S⁰`), `ℤ ∧_S ℤ` of the
S-module `(ℤ, 0)` with itself is infinite: neither the point nor `S`. -/
theorem LSmashStructure.SModule.smash_int_int_infinite :
    Infinite (Canon.Models.BasedSetSmash.car (LSmashStructure.SModule.smash
      Canon.Models.BasedSetSmash.pointedSmash
      ⟨Canon.Models.BasedSetSmash.intAlg, Canon.Models.BasedSetSmash.isSModule _⟩
      ⟨Canon.Models.BasedSetSmash.intAlg, Canon.Models.BasedSetSmash.isSModule _⟩).obj) := by
  change Infinite (Option (Canon.Models.BasedSetSmash.Pt Canon.Models.BasedSetSmash.intAlg ×
    Canon.Models.BasedSetSmash.Pt Canon.Models.BasedSetSmash.intAlg))
  refine Infinite.of_injective (fun n : ℕ => some (⟨((n : ℤ) + 1 : ℤ),
    show ((n : ℤ) + 1 : ℤ) ≠ 0 by omega⟩, ⟨(1 : ℤ), one_ne_zero⟩)) ?_
  intro a b h
  simp only [Option.some.injEq, Prod.mk.injEq, Subtype.mk.injEq, and_true] at h
  exact Int.natCast_inj.mp (add_right_cancel h)

/-- At the based-set model, `F_S(ℤ, ℤ) = S ∧ F(ℤ, ℤ)` is infinite: the based maps `x ↦ (n + 1)x`
give distinct points `(1, x ↦ (n + 1)x)`. -/
theorem LSmashStructure.SModule.functionSpectrum_int_int_infinite :
    Infinite (Canon.Models.BasedSetSmash.car (LSmashStructure.SModule.functionSpectrum
      Canon.Models.BasedSetSmash.pointedSmash
      ⟨Canon.Models.BasedSetSmash.intAlg, Canon.Models.BasedSetSmash.isSModule _⟩
      ⟨Canon.Models.BasedSetSmash.intAlg, Canon.Models.BasedSetSmash.isSModule _⟩)) := by
  change Infinite (Option (Canon.Models.BasedSetSmash.Pt Canon.Models.BasedSetSmash.sphere ×
    Canon.Models.BasedSetSmash.Pt (Canon.Models.BasedSetSmash.fnObj
      Canon.Models.BasedSetSmash.intAlg Canon.Models.BasedSetSmash.intAlg)))
  let f : ℕ → Canon.Models.BasedSetSmash.Pt (Canon.Models.BasedSetSmash.fnObj
      Canon.Models.BasedSetSmash.intAlg Canon.Models.BasedSetSmash.intAlg) := fun n =>
    ⟨⟨fun x : ℤ => ((n : ℤ) + 1) * x, mul_zero _⟩, fun h => by
      have h1 : ((n : ℤ) + 1) * 1 = 0 :=
        congrArg (fun φ : {φ : ℤ → ℤ // φ 0 = 0} => φ.1 1) h
      omega⟩
  refine Infinite.of_injective (fun n => some (⟨some (), Option.some_ne_none _⟩, f n)) ?_
  intro a b h
  simp only [Option.some.injEq, Prod.mk.injEq, true_and] at h
  have h1 := congrArg (fun φ : Canon.Models.BasedSetSmash.Pt (Canon.Models.BasedSetSmash.fnObj
      Canon.Models.BasedSetSmash.intAlg Canon.Models.BasedSetSmash.intAlg) => φ.1.1 1) h
  simp only [f, mul_one] at h1
  exact Int.natCast_inj.mp (add_right_cancel h1)

end CoordinateFree
