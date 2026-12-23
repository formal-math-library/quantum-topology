import Canon.CobordismGeneral.Generation.Proofs.Classes.Disjoint
import Canon.CobordismGeneral.Generation.Proofs.Forms.AxisClasses
import Canon.CobordismGeneral.Generation.Proofs.Forms.Birth
import Canon.CobordismGeneral.Generation.Proofs.Forms.BirthCoordinates
import Canon.CobordismGeneral.Generation.Proofs.Forms.BirthNear
import Canon.CobordismGeneral.Generation.Proofs.Slopes.Axis
import Canon.CobordismGeneral.Generation.Proofs.Slopes.Steps

/-!
# Neighbourhoods with the form of a birth

A birth with the slope of its step in a patch along whose axis the last time has a fold has a
smaller patch with the form of a birth: the restriction to the axis has no curvature there, as the
data are not in the middle of the step, and the slope condition is open and gives the condition
along the axis.

## Main results

* `CobordismGeneral.Generation.exists_birthFormPart_of_patch`: the smaller patch.
* `CobordismGeneral.Generation.exists_birthFormPart_nhds`: births with the slope of their step
  have neighbourhoods with the form.
-/

open CategoryTheory Simplicial Opposite Set Filter Canon Canon.Bordism CobordismLow
open CobordismLow.Opens (value)
open CobordismGeneral.Sites (IsPatchOf)
open scoped ContDiff Topology Matrix

noncomputable section

namespace CobordismGeneral.Generation

open CriticalData

variable {n m N : ℕ} {k : Fin (n + 1) → ℕ} {a : SimplexCategory} {p : Fin (n + 1)}
  {σ : StructuredFamily (fieldStructure (labelType (n + 1))) m k a}
  {W : Set (Point (n + 1) a.len)}
  {dom : Set (Coord (n + 1) × Canon.TopologicalSimplex a.len)}
  {φ : Coord (n + 1) × Canon.TopologicalSimplex a.len → (Fin N → ℝ) × Coord (n + 1)}
  {F : Coord (n + 1) × Canon.TopologicalSimplex a.len → ℝ}
  {sh : ℝ × Canon.TopologicalSimplex a.len → Coord (n + 1)}

/-- **A smaller patch with the form of a birth** around a birth with the slope of its step. -/
theorem exists_birthFormPart_of_patch (hφ : IsPatchOf σ.family.total W dom φ)
    (hF : IsSmoothAlongFibres F univ) (hsh : IsSmoothAlongFibres sh univ)
    (hfold : ∀ s, IsAxisFunction (fun x ↦ F (x, s)) p) (hshp : ∀ z, sh z p = 0)
    (hlast : ∀ q ∈ dom, (φ q).2 (Fin.last n) = F q)
    (hrow : ∀ q ∈ dom, ∀ i : Fin ((p : ℕ) + 1), (p : ℕ) + 1 ≤ n + i →
      (φ q).2 (rowDir i) = q.1 (i.castLE p.isLt) + sh (q.1 p, q.2) (i.castLE p.isLt))
    {x : σ.family.total} (hxW : x.1 ∈ W)
    (hcrit : ∃ c, IsFrameChart (fibre σ.family.total x.1.2) x.1.1 (value σ x).1 c ∧
      fderiv ℝ (fun ξ ↦ (c ξ).2 (Fin.last n)) 0 = 0)
    (hdata : IsCriticalIn (fun J ↦ J.IsBirth p ∧ J.IsBirthSlope p) σ x) :
    ∃ W' : Set (Point (n + 1) a.len), IsOpen W' ∧ x.1 ∈ W' ∧
      birthFormPart p (fun J ↦ J.IsAllowed (p + 1) ∧ J.IsAxisSlope p) σ W' := by
  obtain ⟨c₀, hc₀, hcrit₀⟩ := hcrit
  obtain ⟨q₀, hq₀, hqx⟩ : x.1 ∈ (fun q ↦ inclPoint N (φ q, q.2)) '' dom := by
    rw [hφ.image_eq]
    exact ⟨hxW, x.2⟩
  have hallowed : IsCriticalIn (fun J ↦ J.IsAllowed (p + 1)) σ x := fun c hc hcr ↦
    Or.inr ⟨p, (p : ℕ).lt_succ_self, (hdata c hc hcr).1⟩
  have hflat : deriv (deriv (axisRestriction (fun y ↦ F (y, q₀.2)) p)) (q₀.1 p) = 0 := by
    by_contra hne
    have hmid := (hφ.isCriticalIn_isBeforeBirths_iff hF hfold hlast hq₀ hqx hallowed).2
      fun _ _ ↦ hne
    exact lt_irrefl _ ((hdata c₀ hc₀ hcrit₀).1.index_lt_of_isBeforeBirths
      (isRegular_criticalData hc₀.contDiffAt_snd _) (hmid c₀ hc₀ hcrit₀))
  obtain ⟨W', D, hW', hxW', hD, hpatch, hjets⟩ := exists_axisData_nhds hφ hF hfold hlast
    (isOpenCondition_birthStep p) hq₀ hqx hc₀ hcrit₀
    ⟨hallowed c₀ hc₀ hcrit₀, (hdata c₀ hc₀ hcrit₀).2⟩ hflat
  refine ⟨W', hW', hxW', N, D, φ, F, sh, hpatch, hF, hsh, hfold, hshp, fun q hq ↦ hlast q (hD hq),
    fun q hq ↦ hrow q (hD hq), fun q hq hax x' hx' M hM c hc ↦ ?_⟩
  obtain ⟨hA, hS⟩ := hjets q hq hax x' hx' M hM c hc
  exact ⟨hA, hS.isAxisSlope⟩

/-- **A birth with the slope of its step has a neighbourhood with the form of a birth.** -/
theorem exists_birthFormPart_nhds {p : Fin (n + 1)}
    (y : StructuredFamily (fieldStructure (labelType (n + 1))) m k ⦋0⦌) (x : y.family.total)
    (hcrit : ∃ c, IsFrameChart (fibre y.family.total x.1.2) x.1.1 (value y x).1 c ∧
      fderiv ℝ (fun ξ ↦ (c ξ).2 (Fin.last n)) 0 = 0)
    (hdata : IsCriticalIn (fun J ↦ J.IsBirth p ∧ J.IsBirthSlope p) y x) :
    ∃ W : Set (Point (n + 1) 0), IsOpen W ∧ x.1 ∈ W ∧
      birthFormPart p (fun J ↦ J.IsAllowed (p + 1) ∧ J.IsAxisSlope p) y W := by
  obtain ⟨N, p', W, X₀, r, φ, F, a, hp, -, hxW, -, hφ, -, hF, hfold, -, ha, hap, hlast, hrow⟩ :=
    exists_foldPatch_nhds y x hcrit hdata
  obtain rfl : p' = p := Fin.ext hp
  exact exists_birthFormPart_of_patch (F := fun q ↦ F q.1) (sh := fun z ↦ a z.1) hφ
    (IsSmoothAlongFibres.of_contDiff hF) (IsSmoothAlongFibres.of_contDiff ha) (fun _ ↦ hfold)
    (fun z ↦ hap z.1) hlast hrow hxW hcrit hdata

end CobordismGeneral.Generation
