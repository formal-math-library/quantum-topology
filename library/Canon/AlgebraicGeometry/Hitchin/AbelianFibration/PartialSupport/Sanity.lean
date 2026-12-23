import Canon.AlgebraicGeometry.Hitchin.AbelianFibration.PartialSupport
import Canon.AlgebraicGeometry.Perfectoid.Diamond.SixFunctor.SheafTheory.Sanity
import Canon.Lemmas.ComplementaryLemmas.ProfiniteVSite.Annulus
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Category.LightProfinite.Sequence
import Mathlib.Topology.ContinuousMap.Compact

/-!
# Tests for partial compactly supported cohomology

The example is `𝔾_m` acting on itself over the point, on the v-site of profinite sets `S` with the
rings `C(S, ℚ₂)`, with `ϖ = 2` and the annulus `W = {1/2 ≤ |x| ≤ 1}`.
-/

noncomputable section

namespace AlgebraicGeometry.Perfectoid.PerfdData.GmPartialSupport

open CategoryTheory Opposite Limits ComplementaryLemmas.ProfiniteVSite

universe u v

/-- For a normed field `K`, a function on a profinite set `S` is topologically nilpotent exactly when
its norm is less than `1` everywhere. -/
theorem isTopologicallyNilpotent_iff_norm_lt_one {K : Type} [NormedField K] {S : Profinite.{0}}
    (a : C(S, K)) : ComplementaryLemmas.IsTopologicallyNilpotent (perfdData K) (T := op S) a ↔
      ∀ t, ‖a t‖ < 1 := by
  constructor
  · rintro ⟨Z, s', s, Φ, hs, hΦ, h0⟩ t
    have h := ((map_continuous (F := C(Z, K)) Φ).tendsto _).comp (hs t)
    have e (n : ℕ) : DFunLike.coe (F := C(Z, K)) Φ (s' n t) = a t ^ n :=
      congrArg (fun b : C(S, K) ↦ b t) (hΦ n)
    have e₀ : DFunLike.coe (F := C(Z, K)) Φ (s t) = 0 := congrArg (fun b : C(S, K) ↦ b t) h0
    exact tendsto_pow_atTop_nhds_zero_iff_norm_lt_one.1 (e₀ ▸ h.congr e)
  · intro h
    let F : C(OnePoint ℕ, C(S, K)) := OnePoint.continuousMapMkNat (a ^ ·) 0
      (tendsto_pow_atTop_nhds_zero_of_norm_lt_one ((a.norm_lt_iff one_pos).2 h))
    let i (n : OnePoint ℕ) : S ⟶ Profinite.of (OnePoint ℕ × S) :=
      CompHausLike.ofHom _ ⟨fun t ↦ (n, t), by fun_prop⟩
    exact ⟨_, fun n ↦ i n, i .infty, F.uncurry, fun t ↦ (OnePoint.continuous_iff_from_nat
      fun n ↦ ((n, t) : OnePoint ℕ × S)).1 (by fun_prop), fun n ↦ rfl, rfl⟩

/-- On this site the notion is Mathlib's, for the topological rings `C(S, K)`. -/
theorem isTopologicallyNilpotent_iff {K : Type} [NormedField K] {S : Profinite.{0}} (a : C(S, K)) :
    ComplementaryLemmas.IsTopologicallyNilpotent (perfdData K) (T := op S) a ↔
      IsTopologicallyNilpotent a := by
  rw [isTopologicallyNilpotent_iff_norm_lt_one]
  refine ⟨fun h ↦ tendsto_pow_atTop_nhds_zero_of_norm_lt_one ((a.norm_lt_iff one_pos).2 h),
    fun h t ↦ tendsto_pow_atTop_nhds_zero_iff_norm_lt_one.1 ?_⟩
  exact ((continuous_eval_const t).tendsto (0 : C(S, K))).comp h

/-- The unit `ϖ` of an instance on this site has norm less than `1` everywhere. So its inverse, with
which the two ends of `Y` change places, is not allowed. -/
theorem norm_varpi_lt_one {K : Type} [NormedField K] {L : (perfdData K).PowerBoundedLocus}
    {Y S : Profinite.{0}ᵒᵖ ⥤ Type} {f : Y ⟶ S} (X : GmPartialSupport (perfdData K) L f)
    {T : Profinite.{0}} (s : S.obj (op T)) (t : T) :
    ‖DFunLike.coe (F := C(T, K)) (X.varpi _ s).1 t‖ < 1 :=
  (isTopologicallyNilpotent_iff_norm_lt_one _).1 (X.isTopologicallyNilpotent_varpi _ s) t

/-- The unit `2` of `ℚ₂`. -/
abbrev two : ℚ_[2]ˣ := Units.mk0 2 two_ne_zero

theorem norm_two : ‖(two : ℚ_[2])‖ = 2⁻¹ :=
  mod_cast Padic.norm_p (p := 2)

/-- `𝔾_m` acting on itself over the point, with `ϖ = 2` and the annulus `W = {|ϖ| ≤ |x| ≤ 1}`. -/
def gmModel : GmPartialSupport (perfdData ℚ_[2]) (idLocus ℚ_[2]) (toPt ℚ_[2]) where
  toTranslationDomain := annulusDomain (.inl norm_two)
  action := selfAction ℚ_[2]
  varpi S _ := const two S
  map_varpi _ _ := rfl
  isTopologicallyNilpotent_varpi S _ := (isTopologicallyNilpotent_iff_norm_lt_one _).2 fun _ ↦ by
    change ‖(two : ℚ_[2])‖ < 1
    rw [norm_two]
    norm_num
  γ_hom_app _ _ := rfl

/-- In the example `V_n = {|x| ≤ |ϖ|⁻ⁿ}`: it contains the end `0` of `𝔾_m` and is cut off towards
`∞`. -/
theorem mem_opens_gmModel (n : ℕ) {S : Profinite.{0}} (u : (gm ℚ_[2]).obj (op S)) :
    u ∈ (gmModel.opens.obj n).obj.obj (op S) ↔ ∀ t, ‖val u t‖ ≤ 2 ^ n := by
  change u ∈ ((⨆ (m : ℤ) (_ : -(n : ℤ) ≤ m), (locus _ annulus).preimage
    (mulAut _ two ^ (-m)).hom).sheafify (perfdData ℚ_[2]).vTopology).obj _ ↔ _
  rw [sheafify_translates two isClopen_annulus]
  refine forall_congr' fun t ↦ ?_
  have hx := val_ne_zero u t
  generalize val u t = x at hx
  have h2 (m : ℤ) : ‖((two ^ (-m) : ℚ_[2]ˣ) : ℚ_[2]) * x‖ = 2 ^ m * ‖x‖ := by
    rw [norm_mul, Units.val_zpow_eq_zpow_val, norm_zpow, norm_two, inv_zpow', neg_neg]
  constructor
  · rintro ⟨m, hm, -, h⟩
    rw [h2] at h
    calc ‖x‖ = 2 ^ (-m) * (2 ^ m * ‖x‖) := by
          rw [← mul_assoc, zpow_neg_mul_zpow_self _ two_ne_zero, one_mul]
      _ ≤ 2 ^ (-m) * 1 := by gcongr
      _ ≤ 2 ^ n := by
        rw [mul_one, ← zpow_natCast]
        exact zpow_le_zpow_right₀ one_le_two (by omega)
  · intro h
    obtain ⟨m, hm⟩ := exists_norm_zpow_mul_eq_one (.inl norm_two) x hx
    refine ⟨m, ?_, by rw [hm]; norm_num, hm.le⟩
    rw [h2] at hm
    by_contra hn
    refine hm.not_lt (lt_of_le_of_lt (b := 2 ^ m * 2 ^ n) (by gcongr) ?_)
    rw [← zpow_natCast, ← zpow_add₀ two_ne_zero]
    exact zpow_lt_one_of_neg₀ one_lt_two (by omega)

section CohomologyPlus

universe w w' u₂ v₂

variable {C : Type u} [Category.{v} C] {P : PerfdData.{u, v, w} C} {L : P.PowerBoundedLocus}
  {Y S : Cᵒᵖ ⥤ Type v} {f : Y ⟶ S} (X : GmPartialSupport P L f) {sm : CohomologicalSmoothness C}
  {D : (Cᵒᵖ ⥤ Cat.{v, v}) → Type u₂} [∀ X, Category.{v₂} (D X)] {T : P.SheafTheory sm D}
  (E : ComplementaryLemmas.StableLift.{w'}
    (ComplementaryLemmas.pushforwardSupported T (Functor.whiskerRight f typeToCat)))
  (A : D (Y ⋙ typeToCat))

/-- Cohomology with partial compact support maps to cohomology. -/
theorem nonempty_cohomologyPlus_hom : Nonempty (X.cohomologyPlus E A ⟶
    (T.pushforward (Functor.whiskerRight f typeToCat)).obj A) :=
  (ComplementaryLemmas.nonempty_colimit_hom_pushforward E X.opens).map fun t => t.app A

open scoped Simplicial in
/-- A map from a compact object of `D(S)` to `RΓc⁺(Y, A)` comes from `Rf_*(j_{n!} j_n^* A)` for some
`n`: its support is bounded towards one end. -/
theorem exists_factor_cohomologyPlus {k : E.target _⦋0⦌}
    (hk : SSet.IsCardinalCompact.{0} Cardinal.aleph0 k)
    (φ : E.targetEquiv.functor.obj (SSet.hoObj k) ⟶ X.cohomologyPlus E A) :
    ∃ (n : ℕ) (g : E.targetEquiv.functor.obj (SSet.hoObj k) ⟶
        (T.pushforward (Functor.whiskerRight f typeToCat)).obj
          (((T.supported Y).obj (X.opens.obj n)).obj A))
      (t : (T.supported Y).obj (X.opens.obj n) ⋙
        T.pushforward (Functor.whiskerRight f typeToCat) ⟶ X.toTranslationDomain.auxiliaryFunctor E),
      g ≫ t.app A = φ :=
  E.exists_factor X.opens hk A φ

end CohomologyPlus

end AlgebraicGeometry.Perfectoid.PerfdData.GmPartialSupport
