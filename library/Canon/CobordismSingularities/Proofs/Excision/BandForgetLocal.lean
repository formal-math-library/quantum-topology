import Canon.CobordismProgram.Retract.Proofs.Formal.Collapse
import Canon.CobordismSingularities.Proofs.Excision.BandOfCollar
import Canon.CobordismSingularities.Proofs.Excision.BandPushDeformation

/-!
# Forgetting the band is local

A halved configuration has one collar width, and so does a halved configuration with a band.
A configuration pushed fully by its width carries the band of the labels below, and a pushed band
is that band.  So forgetting the band is a weak equivalence on configurations with one width and
is local on all.

## Main results

* `CobordismSingularities.Excision.isLocal_bandUniformSub_le`: one width, with bands.
* `CobordismSingularities.Excision.isLocal_forget_bandSub`: forgetting the band is local.
* `CobordismSingularities.Excision.isEquivFor_forget_bandSub`: it is an equivalence for a target.
-/

open CategoryTheory Simplicial Opposite Canon Canon.Bordism HigherCat
open CobordismLow.Opens (fieldBord)
open CobordismLow.Generic (atParam)
open CobordismLow.DimensionOne (pullField)
open CobordismProgram.Retract (IsEquivFor)

noncomputable section

namespace CobordismSingularities.Excision

open CobordismLow

variable {n k : ℕ} {X : SingularityShape n (k + 1)}

/-- The configurations with band and one width are configurations with bands. -/
theorem bandUniformSub_le : bandUniformSub (X := X) ≤ bandSub X :=
  fun _ _ _ h ↦ ⟨h.1, h.2.1⟩

/-- **One width, with bands.** The configurations with band and one collar width include locally
in all configurations with bands. -/
theorem isLocal_bandUniformSub_le :
    Local.IsLocal (Local.Sub.homOfLE (bandUniformSub_le (X := X))) :=
  have hU : Tower.IsTrimClosed (bandUniformSub (X := X)) :=
    (isExcisionClass_bandInter X isExcisionClass_uniformCollarSub).trim
  Local.IsLocal.of_comp_comp (α := Local.Sub.homOfLE (bandUniformSub_le (X := X)))
    (β := Tower.halve (bandSub X) (bandUniformSub (X := X)) fun h ↦
      ⟨((isExcisionClass_bandSub X).trim _ h).1, mem_uniformCollarSub_halve h.2⟩)
    (Tower.isLocal_halve hU) (Tower.isLocal_halve (isExcisionClass_bandSub X).trim)

/-- A full amount fitted to a width is a full push. -/
theorem isFullPush_widthPush {m : ℕ} {K : Fin n → ℕ} {a : SimplexCategory}
    {σ : StructuredFamily (fieldStructure (configType X)) m K a} {c : ℝ} (hc : 0 < c)
    (hband : ∀ q ∈ σ.family.intervals.box, collarBand (Fin.last k) (atParam σ q.2) q.1 c) :
    IsFullPush σ (widthPush (ContinuousMap.const (Canon.TopologicalSimplex a.len)
      (1 : unitInterval)) hc).radial where
  exists_width := ⟨c, fun s r hr ↦ by
    have h := pushProfile_eq_one (u := c⁻¹ * r) (by
      rw [← div_eq_inv_mul, le_div_iff₀ hc]
      linarith)
    show 1 < r + ((1 : unitInterval) : ℝ) * pushProfile (c⁻¹ * r)
    rw [h]
    simp
    linarith, hband⟩
  le_toFun s r hr := (widthPush _ hc).le_toFun s hr

/-- Pushed configurations with one width carry a band which pushed banded faces have too. -/
theorem exists_band_pushSimplex (hk : k + 1 ≤ n) {d : Local.Index n} {l : ℕ}
    (z : ((fieldBord (configType X)).obj d) _⦋l⦌) (hz : (uniformCollarSub X).Mem z) :
    ∃ c, ∃ hc : 0 < c, ∃ x, (bandUniformSub (X := X)).Mem x ∧
      ((forgetWeight (configType X) (BandWeight X)).app d).app (op ⦋l⦌) x =
        pushSimplex z (ContinuousMap.const _ 1) hc ∧
      ∀ {L : SimplexCategoryᵒᵖ} (f : op ⦋l⦌ ⟶ L) (y : ((fieldBord (bandType X)).obj d).obj L),
        (bandUniformSub (X := X)).Mem y →
        ((forgetWeight (configType X) (BandWeight X)).app d).app L y =
          ((fieldBord (configType X)).obj d).map f z →
        pushBandSimplex y (ContinuousMap.const _ 1) hc =
          ((fieldBord (bandType X)).obj d).map f x := by
  obtain ⟨hσ, c, hc, hband⟩ := hz
  let σ : StructuredFamily (fieldStructure (configType X)) _ _ ⦋l⦌ := z
  have hh : IsFullPush σ _ := isFullPush_widthPush hc hband
  let x : StructuredFamily (fieldStructure (bandType X)) _ _ ⦋l⦌ :=
    pushLift σ _ hk hσ hh
  have hx : ∀ s, IsBand (atParam x s) := fun s ↦ by
    let u : C(Canon.TopologicalSimplex 0, Canon.TopologicalSimplex l) := ContinuousMap.const _ s
    have hσs : IsConfig (pullField (a := ⦋0⦌) (b := ⦋l⦌) u σ) :=
      (isExcisionClass_configSub X).pull u hσ
    exact (congrArg IsBand (pullField_pushLift hk hσ hh u hσs)).mpr
      (isBand_pushLift hk hσs (hh.pull u))
  refine ⟨c, hc, x, ⟨mem_memberSub.2 hx, mem_pushSimplex hk ⟨hσ, c, hc, hband⟩ _ hc⟩, rfl,
    fun {L} f y hy hyz ↦ ?_⟩
  let τ : StructuredFamily (fieldStructure (bandType X)) _ _ L.unop := y
  let u : C(Canon.TopologicalSimplex L.unop.len, Canon.TopologicalSimplex l) :=
    Canon.TopologicalSimplex.map f.unop
  have hτ : forgetBand τ = pullField (a := L.unop) (b := ⦋l⦌) u σ :=
    hyz.trans ((Stage.fieldPullbacks (configType X)).pull_map f.unop z).symm
  have hhτ : IsFullPush (forgetBand τ) (widthPush (ContinuousMap.const _ 1) hc).radial := by
    rw [hτ]
    exact hh.pull u
  refine ((pushBand_eq_pushLift_of_members hk (mem_memberSub.1 hy.1) hy.2.1 hhτ).trans
    ?_).trans ((Stage.fieldPullbacks (bandType X)).pull_map f.unop x)
  have hσu : IsConfig (pullField (a := L.unop) (b := ⦋l⦌) u σ) := hτ ▸ hy.2.1
  refine Eq.trans ?_ (pullField_pushLift hk hσ hh u hσu).symm
  congr 1

/-- **Forgetting the band on configurations with one width is a weak equivalence.** -/
theorem isWeakEquivalence_forget_uniform (hk : k + 1 ≤ n) (d : Local.Index n) :
    Canon.IsWeakEquivalence ((Local.Sub.restrictMap (forgetWeight (configType X) (BandWeight X))
      _ _ (mapsInto_forget_bandUniformSub (X := X))).app d) :=
  isWeakEquivalence_forget_bandUniformSub hk d fun z hz ↦ exists_band_pushSimplex hk z hz

/-- **Forgetting the band is local.** -/
theorem isLocal_forget_bandSub (hk : k + 1 ≤ n) :
    Local.IsLocal (Local.Sub.restrictMap (forgetWeight (configType X) (BandWeight X)) (bandSub X)
      (configSub X) fun _ hz ↦ hz.2) :=
  Local.Sub.isLocal_restrictMap_of_homOfLE _ (bandUniformSub_le (X := X))
    (uniformCollarSub_le X) mapsInto_forget_bandUniformSub _ isLocal_bandUniformSub_le
    (isLocal_uniformCollarSub_le X)
    (Local.isLocal_of_levelwise fun d ↦
      (HigherCat.Bridge.isWeakEquivalence_iff _).1 (isWeakEquivalence_forget_uniform hk d))

/-- **Forgetting the band is an equivalence for every target.** -/
theorem isEquivFor_forget_bandSub (hk : k + 1 ≤ n)
    {C : HigherCat.SegalGamma ⥤ NUpleSimplicialSpace.{0} n} (hC : Local.IsTarget C) :
    IsEquivFor C (Local.Sub.restrictMap (forgetWeight (configType X) (BandWeight X)) (bandSub X)
      (configSub X) fun _ hz ↦ hz.2) :=
  .of_isLocal (isLocal_forget_bandSub hk) hC

end CobordismSingularities.Excision
