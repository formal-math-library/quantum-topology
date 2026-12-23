import Canon.AlgebraicGeometry.Hitchin.Stability
import Canon.AlgebraicGeometry.Curve.Genus.Sanity
import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Linarith

noncomputable section

universe u

open CategoryTheory Limits

namespace AlgebraicGeometry

namespace Scheme.Modules

attribute [local instance] moduleSections

/-- The sign of `χ`: on `Spec k` over itself, `χ(𝒪) = h⁰ - h¹ = 1 - 0 = 1` (`Γ(𝒪) = k`, and Čech
`H¹` vanishes on an affine scheme).
Catalogue: nt-def-stable-semistable-higgs-bundle. -/
theorem cechEulerChar_unit_spec_self (k : Type u) [Field k] :
    letI : (Spec (.of k)).Over (Spec (.of k)) := ⟨𝟙 _⟩
    cechEulerChar k (SheafOfModules.unit (Spec (.of k)).ringCatSheaf) = 1 := by
  let _ : (Spec (.of k)).Over (Spec (.of k)) := ⟨𝟙 _⟩
  let _ := moduleSections k (SheafOfModules.unit (Spec (.of k)).ringCatSheaf) ⊤
  have h1 := subsingleton_cechH1_of_isAffine k (SheafOfModules.unit (Spec (.of k)).ringCatSheaf)
  have h0 : Module.finrank k Γ(SheafOfModules.unit (Spec (.of k)).ringCatSheaf, ⊤) = 1 := by
    let e : k ≃ₗ[k] Γ(SheafOfModules.unit (Spec (.of k)).ringCatSheaf, ⊤) :=
      { toFun := fun c => (Scheme.ΓSpecIso (.of k)).inv c
        invFun := fun s => (Scheme.ΓSpecIso (.of k)).hom s
        map_add' := fun a b => map_add _ a b
        map_smul' := fun a b => by
          have hs : sectionScalars k (X := Spec (.of k)) ⊤ a =
              (Scheme.ΓSpecIso (.of k)).inv a := by
            have hid : (Spec (.of k) ↘ Spec (.of k)) = 𝟙 _ := rfl
            simp [sectionScalars, hid]
          rw [smul_eq_mul, map_mul]
          exact congrArg (· * (Scheme.ΓSpecIso (.of k)).inv b) hs.symm
        left_inv := fun c => by simp
        right_inv := fun s => (Scheme.ΓSpecIso (.of k)).hom_inv_id_apply s }
    rw [← e.finrank_eq, Module.finrank_self]
  unfold cechEulerChar
  rw [h0, Module.finrank_zero_of_subsingleton]
  rfl

end Scheme.Modules

namespace HiggsPair

variable (k : Type u) [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))] {Ω : X.Modules}

/-- Cross-multiplied slopes: for `0 < r, n`, `a n ≤ b r` iff `(a - r c)/r ≤ (b - n c)/n`. -/
private lemma slope_le_iff (a b c : ℤ) {r n : ℕ} (hr : 0 < r) (hn : 0 < n) :
    a * n ≤ b * r ↔ ((a - r * c : ℤ) : ℚ) / r ≤ ((b - n * c : ℤ) : ℚ) / n := by
  have hr' : (0 : ℚ) < r := by exact_mod_cast hr
  have hn' : (0 : ℚ) < n := by exact_mod_cast hn
  rw [div_le_div_iff₀ hr' hn']
  push_cast
  constructor
  · intro h
    have h' : (a : ℚ) * n ≤ b * r := by exact_mod_cast h
    linarith
  · intro h
    have h' : (a : ℚ) * n ≤ b * r := by linarith
    exact_mod_cast h'

/-- Every Higgs line bundle is stable: there is no subsheaf of rank strictly between `0` and `1`.
Catalogue: nt-def-stable-semistable-higgs-bundle. -/
theorem isStable_of_rank_one (E : HiggsPair X Ω 1) : E.IsStable k := by
  intro r F i _ _ h0 h1 _
  exfalso
  omega

/-- A stable Higgs pair is semistable.
Catalogue: nt-def-stable-semistable-higgs-bundle. -/
theorem IsStable.isSemistable {n : ℕ} {E : HiggsPair X Ω n} (h : E.IsStable k) :
    E.IsSemistable k :=
  fun r F i hi hF h0 hn hinv => (h r F i hi hF h0 hn hinv).le

/-- Semistability is slope semistability for `deg = χ - rk · c`, for every integer `c`
(Riemann–Roch: `c = χ(𝒪_X) = 1 - g`): `(χ(F) - r c)/r ≤ (χ(E) - n c)/n` for invariant `F` of
rank `0 < r < n`.
Catalogue: nt-def-stable-semistable-higgs-bundle. -/
theorem isSemistable_iff_slope {n : ℕ} (E : HiggsPair X Ω n) (c : ℤ) :
    E.IsSemistable k ↔ ∀ (r : ℕ) (F : X.Modules) (i : F ⟶ E.bundle), Mono i →
      Scheme.Modules.IsLocallyFreeOfRank r F → 0 < r → r < n → E.IsInvariant i →
        ((F.cechEulerChar k - r * c : ℤ) : ℚ) / r ≤
          ((E.bundle.cechEulerChar k - n * c : ℤ) : ℚ) / n := by
  constructor
  · intro h r F i hi hF h0 hn hinv
    exact (slope_le_iff _ _ c h0 (h0.trans hn)).mp (h r F i hi hF h0 hn hinv)
  · intro h r F i hi hF h0 hn hinv
    exact (slope_le_iff _ _ c h0 (h0.trans hn)).mpr (h r F i hi hF h0 hn hinv)

variable {k} in
/-- An invariant subsheaf satisfies `θ(F) ⊆ F ⊗ Ω`: `F → E → E ⊗ Ω → coker(F ⊗ Ω → E ⊗ Ω)` is zero.
Catalogue: nt-def-stable-semistable-higgs-bundle. -/
theorem IsInvariant.comp_cokernel_eq_zero {n : ℕ} {E : HiggsPair X Ω n} {F : X.Modules}
    {i : F ⟶ E.bundle} (h : E.IsInvariant i) :
    i ≫ E.field ≫ cokernel.π ((Scheme.Modules.sheafTensorRight Ω).map i) = 0 := by
  obtain ⟨g, hg⟩ := h
  rw [← Category.assoc, ← hg, Category.assoc, cokernel.condition, Limits.comp_zero]

end HiggsPair

namespace Scheme

/-- A torsor under a nontrivial finite group over a nonempty scheme has a nontrivial action: the
trivial action on `Y → Y` is not a torsor (its shear `∐_Γ Y → Y` is not injective).
Catalogue: nt-con-global-curve-realizing-prescribed-local-data-at-a-point-v-an. -/
theorem FiniteGroupTorsor.exists_act_ne_id {Γ : Type u} [Group Γ] [Finite Γ] [Nontrivial Γ]
    {Y : Scheme.{u}} [Nonempty Y] (P : FiniteGroupTorsor Γ Y) : ∃ γ, P.act γ ≠ 𝟙 P.tot := by
  by_contra! h
  obtain ⟨γ, hγ⟩ := exists_ne (1 : Γ)
  have := P.isIso_shear
  have e : Sigma.ι (fun _ : Γ => P.tot) γ = Sigma.ι (fun _ : Γ => P.tot) 1 := by
    rw [← cancel_mono (Sigma.desc fun γ : Γ => pullback.lift (P.act γ) (𝟙 P.tot)
      ((P.act_proj γ).trans (Category.id_comp P.proj).symm))]
    simp only [Sigma.ι_desc, h]
  obtain ⟨y⟩ := ‹Nonempty Y›
  obtain ⟨x, -⟩ := P.surjective.surj y
  have hx := (sigmaι_eq_iff (fun _ : Γ => P.tot) γ 1 x x).mp (by rw [e])
  exact hγ (congrArg Sigma.fst hx)

/-- Degenerate case: for the trivial group the identity `Y → Y` is a torsor (the shear
`∐_{pt} Y → Y ×_Y Y` is an isomorphism), so some torsor has an isomorphism as projection.
Catalogue: nt-con-global-curve-realizing-prescribed-local-data-at-a-point-v-an. -/
theorem FiniteGroupTorsor.exists_isIso_proj_punit (Y : Scheme.{u}) :
    ∃ P : FiniteGroupTorsor PUnit.{u + 1} Y, IsIso P.proj := by
  refine ⟨⟨Y, 𝟙 Y, fun _ => 𝟙 Y, rfl, fun _ _ => by simp, fun _ => by simp,
    inferInstance, inferInstance, inferInstance, ?_⟩, (inferInstance : IsIso (𝟙 Y))⟩
  refine ⟨⟨pullback.fst (𝟙 Y) (𝟙 Y) ≫ Sigma.ι (fun _ : PUnit.{u + 1} => Y) PUnit.unit,
    ?_, ?_⟩⟩
  · apply Sigma.hom_ext
    rintro ⟨⟩
    rw [Sigma.ι_desc_assoc, pullback.lift_fst_assoc, Category.id_comp, Category.comp_id]
  · apply pullback.hom_ext
    · simp only [Category.assoc]
      rw [Sigma.ι_desc_assoc, pullback.lift_fst, Category.comp_id, Category.id_comp]
    · simp only [Category.assoc]
      rw [Sigma.ι_desc_assoc, pullback.lift_snd, Category.comp_id, Category.id_comp]
      simpa using pullback.condition (f := 𝟙 Y) (g := 𝟙 Y)

variable {k Γ O : Type u} [Field k] [Group Γ] [Finite Γ] [CommRing O] [Algebra k O]
  {ρv : FiniteGroupTorsor Γ (Spec (.of O))}

/-- The two marked `k`-points `v` and `∞` of the curve are distinct.
Catalogue: nt-con-global-curve-realizing-prescribed-local-data-at-a-point-v-an. -/
theorem GlobalCurveDatum.v_ne_infty (D : GlobalCurveDatum k Γ O ρv) : D.v ≠ D.infty :=
  fun h => D.rationalPoint_ne (by rw [h])

/-- `α_v` identifies `ρ_{κ,v}` with the pullback of `ρ_κ` along `X_v → X`.
Catalogue: nt-con-global-curve-realizing-prescribed-local-data-at-a-point-v-an. -/
theorem GlobalCurveDatum.nonempty_iso_pullback (D : GlobalCurveDatum k Γ O ρv) :
    Nonempty (ρv.tot ≅ pullback D.torsor.proj (completionMap _ D.complIso)) :=
  ⟨D.isPullback.isoPullback⟩

/-- The marked point `v` lies in the image of `X_v = Spec O_v → X`: the closed point of
`Spec 𝒪̂_{X,v}` (the kernel of `𝒪̂_{X,v} → 𝒪_{X,v}/𝔪_v`) lies over the closed point of
`Spec 𝒪_{X,v}`, which maps to `v`.
Catalogue: nt-con-global-curve-realizing-prescribed-local-data-at-a-point-v-an. -/
theorem GlobalCurveDatum.rationalPoint_v_mem_range_completionMap
    (D : GlobalCurveDatum k Γ O ρv) :
    rationalPoint D.v ∈ Set.range (completionMap _ D.complIso).base := by
  set x := rationalPoint D.v
  let m := IsLocalRing.maximalIdeal (D.curve.presheaf.stalk x)
  have : (m ^ 1).IsPrime := by
    rw [pow_one]; exact (IsLocalRing.maximalIdeal.isMaximal _).isPrime
  let ψ : D.curve.completedStalk x →+* _ ⧸ m ^ 1 := (AdicCompletion.evalₐ m 1).toRingHom
  have : (RingHom.ker ψ).IsPrime := RingHom.ker_isPrime ψ
  let q : PrimeSpectrum O :=
    ⟨(RingHom.ker ψ).comap (D.complIso : O →+* D.curve.completedStalk x), inferInstance⟩
  refine ⟨q, ?_⟩
  have hq : (Spec.map (CommRingCat.ofHom ((D.complIso.symm : D.curve.completedStalk x →+* O).comp
      (algebraMap (D.curve.presheaf.stalk x) (D.curve.completedStalk x))))).base q =
      IsLocalRing.closedPoint (D.curve.presheaf.stalk x) := by
    refine PrimeSpectrum.ext (Ideal.ext fun a => ?_)
    change ψ (D.complIso (D.complIso.symm (algebraMap _ _ a))) = 0 ↔ a ∈ m
    rw [RingEquiv.apply_symm_apply]
    change AdicCompletion.evalₐ m 1 (AdicCompletion.of m _ a) = 0 ↔ _
    rw [AdicCompletion.evalₐ_of, Ideal.Quotient.eq_zero_iff_mem, pow_one]
  change (D.curve.fromSpecStalk x).base ((Spec.map (CommRingCat.ofHom
    ((D.complIso.symm : D.curve.completedStalk x →+* O).comp
      (algebraMap (D.curve.presheaf.stalk x) (D.curve.completedStalk x))))).base q) = x
  rw [hq]
  exact Scheme.fromSpecStalk_closedPoint

end Scheme

end AlgebraicGeometry
