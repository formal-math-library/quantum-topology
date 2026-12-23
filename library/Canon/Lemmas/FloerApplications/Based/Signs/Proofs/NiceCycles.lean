/-
Lemmas only: a based realisation of the nice model has its cycles over the integers.
-/
import Canon.Lemmas.FloerApplications.Based.Signs.Proofs.NiceOrbits
import Canon.Lemmas.FloerApplications.Signs.Cycle.Proofs.PointTwist
import Canon.Lemmas.FloerApplications.Signs.Nice.ZeroDifferential
import Canon.Lemmas.FloerApplications.Signs.RatioSign
import Canon.Lemmas.FloerApplications.Signs.Triangular.Matching
import Canon.Lemmas.FloerAnalysis.CLS.DomainDetermines.OffPoint

/-!
# The cycles over the integers of a based realisation

Let a path count the discs of a realisation of the nice model as near the complex structure, each
with a sign, and let the signed broken pairs over every class cancel.  Then one of finitely many
systems of orientations, given before the path and twisted at points, lifts every cycle modulo two
of the model to a cycle of the signed hat count, whose reduction is the matrix (Ozsváth and Szabó,
Proposition 9.4).  The twist is at one point of `stripA`, one of `capB` and one of a bigon of every
thin pair.

## Main results

* `FarFloer.Based.exists_system_realisationCycles`: the systems and the cycles.
* `FarFloer.Based.exists_system_hatSigned_eq_zero`: so a diagram with at most as many generators
  as cycles and the same group has zero differential.
-/

open Set Function HeegaardFloer FloerAnalysis FloerAnalysis.NiceModel
open FarFloer.Signs (exists_orientation_twist_at_points exists_niceCycles cast_niceEntry niceEntry
  diskSign_eq_mul_of_hasSignRatio eq_zero_of_niceGroup nonempty_linearEquiv_of_bijective_homology)
open scoped Manifold ContDiff

noncomputable section

namespace FarFloer.Based

variable {N : BasedDiagram} {ι : Type*} [Fintype ι] [DecidableEq ι] (R : NiceRealisation N ι)

section

variable {A : AnalyticData N} (o : Systems A)

omit [DecidableEq ι] in
/-- Cycles of the signs of the model are cycles of the signed hat count. -/
theorem hatSigned_sum_single_eq_zero
    {J : EndomorphismPath 𝓘(ℝ, Fin N.d → ℂ) (SymmetricProductSpace N.Surface N.d)}
    {σ : Gen × (ι → Bool) → Gen × (ι → Bool) → Coeff × (ι → ℤ × ℤ) → ℤˣ}
    (h : ∀ x y, hatSigned o J (Finsupp.single ⟨R.generator x, mem_univ _⟩ 1)
      ⟨R.generator y, mem_univ _⟩ = niceEntry σ x y) {co : Gen → ℤ} {r : ι → Bool}
    (hco : ∀ y, ∑ g, co g * niceEntry σ (g, r) y = 0) :
    hatSigned o J (∑ g, Finsupp.single ⟨R.generator (g, r), mem_univ _⟩ (co g)) = 0 := by
  refine Finsupp.ext fun ⟨w, _⟩ => ?_
  obtain ⟨y, rfl⟩ := R.bijective_generator.surjective w
  rw [map_sum, Finsupp.finsetSum_apply, Finsupp.coe_zero, Pi.zero_apply, ← hco y]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [← Finsupp.smul_single_one, map_smul, Finsupp.smul_apply, h, smul_eq_mul]

omit [Fintype ι] [DecidableEq ι] in
/-- The signed hat complex on the generators of the model. -/
theorem exists_modelComplex
    (J : EndomorphismPath 𝓘(ℝ, Fin N.d → ℂ) (SymmetricProductSpace N.Surface N.d))
    (hsq : hatSigned o J ∘ₗ hatSigned o J = 0) :
    ∃ D : (Gen × (ι → Bool) →₀ ℤ) →ₗ[ℤ] (Gen × (ι → Bool) →₀ ℤ), D ∘ₗ D = 0 ∧
      (∀ x y, D (Finsupp.single x 1) y = hatSigned o J
        (Finsupp.single ⟨R.generator x, mem_univ _⟩ 1) ⟨R.generator y, mem_univ _⟩) ∧
      (∀ (r : ι → Bool) (co : Gen → ℤ),
        hatSigned o J (∑ g, Finsupp.single ⟨R.generator (g, r), mem_univ _⟩ (co g)) = 0 →
          D (∑ g, Finsupp.single (g, r) (co g)) = 0) ∧
      Nonempty ((LinearMap.ker D ⧸ (LinearMap.range D).submoduleOf (LinearMap.ker D)) ≃ₗ[ℤ]
        hatGroup o J) := by
  let e : (Gen × (ι → Bool) →₀ ℤ) ≃ₗ[ℤ] (↥(univ : Set N.Generator) →₀ ℤ) :=
    Finsupp.domLCongr ((Equiv.ofBijective _ R.bijective_generator).trans (Equiv.Set.univ _).symm)
  have he : ∀ x n, e (Finsupp.single x n) = Finsupp.single ⟨R.generator x, mem_univ _⟩ n :=
    fun x n => by simp [e, Finsupp.domCongr_apply]
  have hes : ∀ v x, e.symm v x = v ⟨R.generator x, mem_univ _⟩ := fun v x => by
    simp [e, Finsupp.domCongr_apply]
  let D := e.symm.toLinearMap ∘ₗ hatSigned o J ∘ₗ e.toLinearMap
  refine ⟨D, LinearMap.ext fun v => ?_, fun x y => by simp [D, he, hes], fun r co h => ?_,
    nonempty_linearEquiv_of_bijective_homology (f := e.toLinearMap)
      (LinearMap.ext fun v => by simp [D]) (fun a _ ⟨u, hu⟩ => ⟨e.symm u, by simp [D, hu]⟩)
      fun b hb => ⟨e.symm b, by simp [D, hb], 0, by simp⟩⟩
  · simp only [D, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply,
      show hatSigned o J (hatSigned o J (e v)) = 0 from LinearMap.congr_fun hsq _, map_zero,
      LinearMap.zero_apply]
  · simp only [D, LinearMap.comp_apply, LinearEquiv.coe_coe, map_sum e, he]
    rw [h, map_zero]

end

variable (A : AnalyticData N) (o : Systems A)

/-- **The cycles of a realisation over the integers.** -/
theorem exists_system_realisationCycles :
    ∃ W : Set (Systems A), W.Finite ∧
      ∀ J, HasPolygonCounts N J → HasOrbitSigns A J → HasHatPairSums o J →
    ∃ o' ∈ W,
      (∀ x y, (hatSigned o' J (Finsupp.single ⟨R.generator x, mem_univ _⟩ 1)
        ⟨R.generator y, mem_univ _⟩ : ZMod 2) = if x.2 = y.2 then matrix x.1 y.1 else 0) ∧
      ∀ (r : ι → Bool) (i : Fin 4), ∃ co : Gen → ℤ,
        (∀ g, (co g : ZMod 2) = if g ∈ cycleSupport i then 1 else 0) ∧
          hatSigned o' J
            (∑ g, Finsupp.single ⟨R.generator (g, r), mem_univ _⟩ (co g)) = 0 := by
  classical
  -- points for the twist and the twisted systems
  let j : Bool ⊕ ι → RegionName ι :=
    Sum.elim (fun b => .inl (bif b then .stripA else .capB)) fun l => .inr (l, true)
  choose p hp using fun i => R.table.region_nonempty (j i)
  have hk : 0 < N.k := by
    obtain ⟨q, hq, -⟩ := DomainDetermines.exists_mem_offCurves N.isCurveFamily_lower
      N.isCurveFamily_upper N.crosses ⟨0, N.d_pos⟩
    obtain ⟨m, -, -⟩ := N.lower_component q (by simpa using hq)
    exact m.pos
  choose tw htw using fun s => exists_orientation_twist_at_points N.isCurveFamily_lower
    N.isCurveFamily_upper N.crosses o
    (fun i => RegionTable.mem_offCurves (R.table.region_mem _) (hp i)) (N.w_notMem ⟨0, hk⟩)
    (s : Bool ⊕ ι → ℤˣ)
  refine ⟨range tw, finite_range tw, fun J hcounts hsign hpairs => ?_⟩
  obtain ⟨Ω⟩ := nonempty_niceOrbits R hcounts
  have hunit : ∀ x y c h, IsUnit (o.diskSign J (Ω.cls x y c h) (Ω.orbit x y c h)) :=
    fun x y c h => Int.isUnit_iff.2 (hsign o _ _ _ (((Ω.isHatClass x y c h).1 1).2 rfl) _
      (by rw [Ω.moduli_eq]; exact mem_singleton _))
  let σ : Gen × (ι → Bool) → Gen × (ι → Bool) → Coeff × (ι → ℤ × ℤ) → ℤˣ := fun x y c =>
    if h : IsIndexOne x y c then (hunit x y c h).unit else 1
  have hσ : ∀ x y c h, o.diskSign J (Ω.cls x y c h) (Ω.orbit x y c h) = σ x y c :=
    fun x y c h => by simp [σ, dif_pos h]
  obtain ⟨sA, sB, t, hcycles⟩ := exists_niceCycles (σ := σ) (Ω.mul_eq_neg o hσ hpairs)
  set s : Bool ⊕ ι → ℤˣ := Sum.elim (fun i => bif i then sA else sB) t
  have hentry := Ω.hatSigned_apply (tw s)
    (σ := fun x y c => sA ^ c.1.stripA * sB ^ c.1.capB * (∏ l, t l ^ (c.2 l).1) * σ x y c)
    fun x y c h => by
      rw [diskSign_eq_mul_of_hasSignRatio (htw s _ _ _ _ (Ω.isDomain x y c h)) J, hσ,
        Units.val_mul]
      congr 2
      simp only [R.spread_w, R.table.spread_apply _ (hp _), sub_zero, Fintype.prod_sum_type,
        Fintype.prod_bool]
      rfl
  refine ⟨tw s, mem_range_self s, fun x y => by rw [hentry, cast_niceEntry], fun r i => ?_⟩
  obtain ⟨co, hco, hzero⟩ := hcycles r i
  exact ⟨co, hco, hatSigned_sum_single_eq_zero R (tw s) hentry hzero⟩

include R in
/-- **Zero differential next to a realisation.**  There are finitely many systems of the
realisation such that, at a path with its counts, if each of them squares to zero and has one on a
diagram with at most `2 ^ (n + 2)` generators with the same group, some system there has zero
differential. -/
theorem exists_system_hatSigned_eq_zero :
    ∃ W : Set (Systems A), W.Finite ∧
      ∀ J, HasPolygonCounts N J → HasOrbitSigns A J → HasHatPairSums o J →
        (∀ o₁ ∈ W, hatSigned o₁ J ∘ₗ hatSigned o₁ J = 0) →
      ∀ {P : BasedDiagram} {B : AnalyticData P} (g : Systems A → Systems B)
        {J' : EndomorphismPath 𝓘(ℝ, Fin P.d → ℂ) (SymmetricProductSpace P.Surface P.d)},
        Nat.card P.Generator ≤ 2 ^ (Fintype.card ι + 2) →
        (∀ o₁ ∈ W, Nonempty (hatGroup o₁ J ≃+ hatGroup (g o₁) J')) →
        ∃ o₁ ∈ W, hatSigned (g o₁) J' = 0 := by
  obtain ⟨W, hW, hcycles⟩ := exists_system_realisationCycles R A o
  refine ⟨W, hW, fun J hcounts hsign hpairs hsquare P B g J' hcard hgroup => ?_⟩
  obtain ⟨o₁, ho₁, hmat, hcyc⟩ := hcycles J hcounts hsign hpairs
  obtain ⟨φ⟩ := hgroup o₁ ho₁
  have := P.finite_generator
  have := Fintype.ofFinite ↥(univ : Set P.Generator)
  obtain ⟨D, hD, hentry, hzero, ⟨e⟩⟩ := exists_modelComplex R o₁ J (hsquare o₁ ho₁)
  refine ⟨o₁, ho₁, eq_zero_of_niceGroup (fun x y => by rw [hentry, hmat]) (fun r i => ?_) hD
    (by rwa [← Nat.card_eq_fintype_card, Nat.card_congr (Equiv.Set.univ _)])
    (e.toAddEquiv.trans φ)⟩
  obtain ⟨co, hco, h⟩ := hcyc r i
  exact ⟨co, hco, hzero r co h⟩

end FarFloer.Based

end
