/-
Twist bands for other tuples of generators and on diffeomorphic surfaces.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Casson.TwistBand
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Casson.TwistTuples
import Canon.Other.Proofs.Lemmas.Manifold.Cylinder
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Geometry.Manifold.Diffeomorph

/-!
# Moving twist bands

A band for the second generator of a flipped handle is, run backwards, one for the first
generator.  A band for the first generator of the second of two merged handles, run backwards and
turned over, is one for the curve joining them.  A diffeomorphism carries bands to bands.

## Main statements

* `FarTopology.InstantonClosed.Casson.TwistBand.nonempty_first`
* `FarTopology.InstantonClosed.Casson.TwistBand.nonempty_mix`
* `FarTopology.InstantonClosed.Casson.TwistBand.nonempty_map`
-/

noncomputable section

open Set SU2Rep
open scoped Manifold ContDiff unitInterval

open Path.Homotopic.Quotient renaming mk → pmk

namespace FarTopology.InstantonClosed.Casson

variable {S : Type*} [TopologicalSpace S] {x₀ : S}

/-- The class of a loop followed by another. -/
theorem fromPath_mk_trans (p q : Path x₀ x₀) :
    FundamentalGroup.fromPath (pmk (p.trans q)) =
      FundamentalGroup.fromPath (pmk q) * FundamentalGroup.fromPath (pmk p) :=
  rfl

/-- The class of a reversed loop. -/
theorem fromPath_mk_symm (p : Path x₀ x₀) :
    FundamentalGroup.fromPath (pmk p.symm) = (FundamentalGroup.fromPath (pmk p))⁻¹ :=
  rfl

/-- The classes of the loops in a set through the base point. -/
def loopsIn {A : Set S} (h : x₀ ∈ A) : Subgroup (FundamentalGroup S x₀) where
  carrier := {y | ∃ p : Path x₀ x₀, FundamentalGroup.fromPath (pmk p) = y ∧ ∀ τ, p τ ∈ A}
  one_mem' := ⟨Path.refl x₀, rfl, fun _ => h⟩
  mul_mem' := by
    rintro _ _ ⟨p, rfl, hp⟩ ⟨q, rfl, hq⟩
    refine ⟨q.trans p, fromPath_mk_trans q p, fun τ => ?_⟩
    rw [Path.trans_apply]
    split_ifs
    exacts [hq _, hp _]
  inv_mem' := by
    rintro _ ⟨p, rfl, hp⟩
    exact ⟨p.symm, fromPath_mk_symm p, fun τ => hp _⟩

/-- A path in a set followed by another one stays in it. -/
theorem trans_mem {a b c : S} {p : Path a b} {q : Path b c} {A : Set S} (hp : ∀ τ, p τ ∈ A)
    (hq : ∀ τ, q τ ∈ A) (τ : I) : p.trans q τ ∈ A := by
  rw [Path.trans_apply]
  split_ifs
  exacts [hp _, hq _]

/-- The class of a loop followed by a path, an arc and a path back, with the paths lengthened by
loops at both ends. -/
theorem fromPath_mk_lengthened {a b : S} (P Q : Path x₀ x₀) (p : Path x₀ a) (m : Path a b)
    (q : Path b x₀) :
    FundamentalGroup.fromPath (pmk (((P.trans p).trans m).trans (q.trans Q))) =
      FundamentalGroup.fromPath (pmk Q) * FundamentalGroup.fromPath (pmk ((p.trans m).trans q)) *
        FundamentalGroup.fromPath (pmk P) := by
  rw [mul_assoc, ← fromPath_mk_trans, ← fromPath_mk_trans]
  simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.trans_assoc]

/-- The image of the class of a loop is the class of the image. -/
theorem fromPath_mk_map {S' : Type*} [TopologicalSpace S'] {F : S → S'} (hF : Continuous F)
    (p : Path x₀ x₀) :
    FundamentalGroup.mapOfEq (⟨F, hF⟩ : C(S, S')) (rfl : F x₀ = F x₀)
        (FundamentalGroup.fromPath (pmk p)) = FundamentalGroup.fromPath (pmk (p.map hF)) := by
  rw [FundamentalGroup.mapOfEq_apply]
  rfl

variable [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] {g : ℕ}

namespace TwistBand

variable {x : Fin g × Fin 2 → FundamentalGroup S x₀} {T : TwistCurve g}

/-- The band is continuous. -/
theorem continuous_band (B : TwistBand x₀ x T) : Continuous B.band :=
  B.isLocalDiffeomorph.contMDiff.continuous

/-- The inner strip does not pass through the base point. -/
theorem base_notMem_innerStrip (B : TwistBand x₀ x T) : x₀ ∉ innerStrip B.band := fun h =>
  B.start_notMem 0 (by rwa [B.start.source])

/-- The loops off the inner strip. -/
def offStrip (B : TwistBand x₀ x T) : Subgroup (FundamentalGroup S x₀) :=
  loopsIn (A := (innerStrip B.band)ᶜ) B.base_notMem_innerStrip

/-- The fixed elements lie off the inner strip. -/
theorem fixedElements_subset (B : TwistBand x₀ x T) :
    T.fixedElements x ⊆ B.offStrip := fun _ hy => B.fixed_notMem _ hy

/-- The change of parameters that turns a band round. -/
def turnParam (κ : ℝ ≃L[ℝ] ℝ) : (ℝ × ℝ) ≃L[ℝ] ℝ × ℝ :=
  (ContinuousLinearEquiv.neg ℝ).prodCongr κ

/-- The value of the change of parameters. -/
theorem turnParam_apply (κ : ℝ ≃L[ℝ] ℝ) (p : ℝ × ℝ) : turnParam κ p = (-p.1, κ p.2) := rfl

variable (B : TwistBand x₀ x T) (κ : ℝ ≃L[ℝ] ℝ)

/-- A turned band is a local diffeomorphism. -/
theorem isLocalDiffeomorph_turn :
    IsLocalDiffeomorph 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ (B.band ∘ turnParam κ) := fun p =>
  IsLocalDiffeomorph.comp B.isLocalDiffeomorph (turnParam κ).toDiffeomorph.isLocalDiffeomorph p

/-- A turned band closes up. -/
theorem periodic_turn (u : ℝ) :
    Function.Periodic (fun τ => (B.band ∘ turnParam κ) (τ, u)) (2 * Real.pi) := fun τ => by
  simpa [turnParam_apply, neg_add, sub_eq_add_neg, add_comm] using
    (B.periodic (κ u)).sub_eq (-τ)

/-- A turned band is embedded modulo the period. -/
theorem injective_mod_turn (p p' : ℝ × ℝ)
    (h : (B.band ∘ turnParam κ) p = (B.band ∘ turnParam κ) p') :
    p.2 = p'.2 ∧ ∃ k : ℤ, p'.1 = p.1 + k * (2 * Real.pi) := by
  obtain ⟨h2, k, hk⟩ := B.injective_mod _ _ h
  simp only [turnParam_apply] at h2 hk
  exact ⟨κ.injective h2, -k, by push_cast; linarith⟩

/-- Turning does not change the image of a symmetric strip. -/
theorem image_turn {c : ℝ} (hκ : ∀ u, |κ u| = |u|) :
    (B.band ∘ turnParam κ) '' (univ ×ˢ Icc (-c) c) = B.band '' (univ ×ˢ Icc (-c) c) := by
  rw [image_comp]
  congr 1
  ext ⟨a, u⟩
  constructor
  · rintro ⟨⟨b, v⟩, ⟨-, hv⟩, e⟩
    simp only [turnParam_apply, Prod.mk.injEq] at e
    exact ⟨mem_univ _, abs_le.1 (by rw [← e.2, hκ]; exact abs_le.2 hv)⟩
  · rintro ⟨-, hu⟩
    refine ⟨(-a, κ.symm u), ⟨mem_univ _, abs_le.1 ?_⟩, by simp [turnParam_apply]⟩
    rw [← hκ, κ.apply_symm_apply]
    exact abs_le.2 hu

/-- The loop along a side of a band in negative time. -/
def sideLoop (c : ℝ) : Path (B.band (0, c)) (B.band (0, c)) where
  toFun τ := B.band (-(2 * Real.pi * τ), c)
  continuous_toFun := B.continuous_band.comp (by fun_prop)
  source' := by simp
  target' := by simpa using (B.periodic c).sub_eq 0

/-- The lower side in negative time is the reversed lower loop. -/
theorem sideLoop_neg_one : B.sideLoop (-1) = B.lower.symm :=
  Path.ext <| funext fun τ => by
    rw [Path.symm_apply, Function.comp_apply, B.lower_apply, unitInterval.coe_symm_eq]
    exact ((congrArg (fun r => B.band (r, (-1 : ℝ))) (by ring :
      2 * Real.pi * (1 - (τ : ℝ)) = -(2 * Real.pi * τ) + 2 * Real.pi)).trans
        (B.periodic (-1) _)).symm

/-- The two sides of a band are carried to each other across it. -/
theorem mk_sideLoop :
    pmk (B.sideLoop 1) =
      ((pmk B.across).symm.trans (pmk B.lower).symm).trans (pmk B.across) := by
  rw [← Path.Homotopic.Quotient.mk_symm, ← Path.Homotopic.Quotient.mk_symm,
    ← sideLoop_neg_one, ← Path.Homotopic.Quotient.mk_trans, ← Path.Homotopic.Quotient.mk_trans]
  let A : Path ((0, 1) : ℝ × ℝ) (-(2 * Real.pi), 1) :=
    { toFun := fun τ => (-(2 * Real.pi * τ), 1)
      continuous_toFun := by fun_prop
      source' := by simp
      target' := by simp }
  let P : Path ((0, 1) : ℝ × ℝ) (0, -1) :=
    { toFun := fun τ => (0, 1 - 2 * τ)
      continuous_toFun := by fun_prop
      source' := by simp
      target' := by norm_num }
  let Q : Path ((0, -1) : ℝ × ℝ) (-(2 * Real.pi), -1) :=
    { toFun := fun τ => (-(2 * Real.pi * τ), -1)
      continuous_toFun := by fun_prop
      source' := by simp
      target' := by simp }
  let R : Path ((-(2 * Real.pi), -1) : ℝ × ℝ) (-(2 * Real.pi), 1) :=
    { toFun := fun τ => (-(2 * Real.pi), 2 * τ - 1)
      continuous_toFun := by fun_prop
      source' := by simp
      target' := by norm_num }
  have hper : ∀ u, B.band (0, u) = B.band (-(2 * Real.pi), u) := fun u => by
    simpa using ((B.periodic u).sub_eq 0).symm
  have hh := ((SimplyConnectedSpace.paths_homotopic A ((P.trans Q).trans R)).map
    ⟨B.band, B.continuous_band⟩).pathCast rfl (hper 1)
  have e1 : (A.map B.continuous_band).cast rfl (hper 1) = B.sideLoop 1 :=
    Path.ext (funext fun τ => rfl)
  have e2 : (((P.trans Q).trans R).map B.continuous_band).cast rfl (hper 1) =
      (B.across.symm.trans (B.sideLoop (-1))).trans B.across := by
    refine Path.ext (funext fun τ => ?_)
    simp only [Path.cast_coe, Path.map_coe, Function.comp_apply, Path.trans_apply]
    split_ifs
    · simp only [P, Path.coe_mk_mk, Path.symm_apply, Function.comp_apply, B.across_apply,
        unitInterval.coe_symm_eq]
      ring_nf
    · rfl
    · simp only [R, Path.coe_mk_mk, B.across_apply]
      exact (hper _).symm
  exact Path.Homotopic.Quotient.eq.2 (e1 ▸ e2 ▸ hh)

end TwistBand

namespace TwistBand

variable {x : Fin g × Fin 2 → FundamentalGroup S x₀}

/-- A band for the second generator of a flipped handle gives one for the first generator. -/
theorem nonempty_first {i : Fin g} (B : TwistBand x₀ (flipHandle i x) (.second i)) :
    Nonempty (TwistBand x₀ x (.first i)) := by
  set κ := ContinuousLinearEquiv.refl ℝ ℝ
  have hκ : ∀ u, |κ u| = |u| := fun u => rfl
  obtain ⟨p, hp, hpA⟩ : (x (i, 0))⁻¹ ∈ B.offStrip :=
    B.fixedElements_subset ⟨(i, 1), by simp, by simp [flipHandle]⟩
  have hs : innerStrip (B.band ∘ turnParam κ) = innerStrip B.band := B.image_turn κ hκ
  have h0 : ∀ u : ℝ, (B.band ∘ turnParam κ) (0, u) = B.band (0, u) := fun u => by
    simp [turnParam_apply, κ]
  have hmem : ∀ τ, p.symm τ ∈ (innerStrip B.band)ᶜ := fun τ => hpA _
  refine ⟨{
    band := B.band ∘ turnParam κ
    isLocalDiffeomorph := B.isLocalDiffeomorph_turn κ
    periodic := B.periodic_turn κ
    injective_mod := B.injective_mod_turn κ
    base_notMem := by rw [B.image_turn κ hκ]; exact B.base_notMem
    start := (p.symm.trans B.start).cast rfl (h0 _)
    across := B.across.cast (h0 _) (h0 _)
    across_apply := fun τ => by rw [Path.cast_coe, B.across_apply, h0]
    lower := B.lower.symm.cast (h0 _) (h0 _)
    lower_apply := fun τ => by
      rw [Path.cast_coe, ← sideLoop_neg_one]
      simp [sideLoop, turnParam_apply, κ]
    finish := (B.finish.trans p).cast (h0 _) rfl
    start_notMem := fun τ => by
      rw [hs, Path.cast_coe]; exact trans_mem hmem B.start_notMem τ
    finish_notMem := fun τ => by
      rw [hs, Path.cast_coe]; exact trans_mem B.finish_notMem hpA τ
    crossing_eq := ?_
    lower_eq := ?_
    fixed_notMem := ?_ }⟩
  · refine (congrArg (fun q => FundamentalGroup.fromPath (pmk q)) (?_ : _ =
      ((p.symm.trans B.start).trans B.across).trans (B.finish.trans p))).trans ?_
    · exact Path.ext (funext fun τ => by simp [Path.trans_apply])
    rw [fromPath_mk_lengthened, fromPath_mk_symm, hp, B.crossing_eq]
    have e : flipHandle i x (i, 0) = x (i, 0) * x (i, 1) * (x (i, 0))⁻¹ := by simp [flipHandle]
    show (x (i, 0))⁻¹ * flipHandle i x (i, 0) * ((x (i, 0))⁻¹)⁻¹ = x (i, 1)
    rw [e]; group
  · refine (congrArg (fun q => FundamentalGroup.fromPath (pmk q)) (?_ : _ =
      ((p.symm.trans B.start).trans B.lower.symm).trans (p.symm.trans B.start).symm)).trans ?_
    · exact Path.ext (funext fun τ => by simp [Path.trans_apply, Path.symm_apply])
    rw [Path.trans_symm, Path.symm_symm, fromPath_mk_lengthened, fromPath_mk_symm, hp]
    rw [show (B.start.trans B.lower.symm).trans B.start.symm =
        (B.start.trans B.lower.symm).trans B.start.symm from rfl,
      show FundamentalGroup.fromPath (pmk ((B.start.trans B.lower.symm).trans B.start.symm)) =
        (FundamentalGroup.fromPath (pmk ((B.start.trans B.lower).trans B.start.symm)))⁻¹ by
        rw [← fromPath_mk_symm]
        simp [Path.Homotopic.Quotient.mk_trans, Path.trans_symm,
          Path.Homotopic.Quotient.trans_assoc], B.lower_eq, curveValue_flipHandle]
    simp only [curveValue]
    group
  · rintro y ⟨q, hq, rfl⟩
    show x q ∈ loopsIn (A := (innerStrip (B.band ∘ turnParam κ))ᶜ) (hs ▸ B.base_notMem_innerStrip)
    simp only [hs]
    show x q ∈ B.offStrip
    rcases eq_or_ne q (i, 0) with rfl | hq0
    · exact inv_inv (x (i, 0)) ▸ B.offStrip.inv_mem ⟨p, hp, hpA⟩
    · refine B.fixedElements_subset ⟨q, hq0, ?_⟩
      rw [flipHandle, Function.update_of_ne hq, Function.update_of_ne hq0]

/-- A band for the first generator of the second of two merged handles gives one for the curve
joining them. -/
theorem nonempty_mix {i j : Fin g} (hij : (j : ℕ) = i + 1)
    (B : TwistBand x₀ (mergeHandles i j x) (.first j)) :
    Nonempty (TwistBand x₀ x (.mix i j hij)) := by
  have hne : i ≠ j := TwistCurve.ne_of_mix hij
  set κ := ContinuousLinearEquiv.neg ℝ (M := ℝ)
  have hκ : ∀ u, |κ u| = |u| := fun u => abs_neg u
  obtain ⟨p, hp, hpA⟩ : x (j, 1) ∈ B.offStrip :=
    B.fixedElements_subset ⟨(i, 1), by simp [hne], by simp [mergeHandles, hne]⟩
  have hs : innerStrip (B.band ∘ turnParam κ) = innerStrip B.band := B.image_turn κ hκ
  have h0 : ∀ u : ℝ, (B.band ∘ turnParam κ) (0, u) = B.band (0, -u) := fun u => by
    simp [turnParam_apply, κ]
  have h1 : (B.band ∘ turnParam κ) (0, -1) = B.band (0, 1) := by rw [h0, neg_neg]
  have hsymm : ∀ τ, p.symm τ ∈ (innerStrip B.band)ᶜ := fun τ => hpA _
  refine ⟨{
    band := B.band ∘ turnParam κ
    isLocalDiffeomorph := B.isLocalDiffeomorph_turn κ
    periodic := B.periodic_turn κ
    injective_mod := B.injective_mod_turn κ
    base_notMem := by rw [B.image_turn κ hκ]; exact B.base_notMem
    start := (p.trans B.finish.symm).cast rfl h1
    across := B.across.symm.cast h1 (h0 _)
    across_apply := fun τ => by
      rw [Path.cast_coe, Path.symm_apply, Function.comp_apply, B.across_apply, h0,
        unitInterval.coe_symm_eq]
      congr 2; ring
    lower := (B.sideLoop 1).cast h1 h1
    lower_apply := fun τ => by
      show B.band (-(2 * Real.pi * τ), 1) = B.band (-(2 * Real.pi * τ), -(-1))
      rw [neg_neg]
    finish := (B.start.symm.trans p.symm).cast (h0 _) rfl
    start_notMem := fun τ => by
      rw [hs, Path.cast_coe]; exact trans_mem hpA (fun τ => B.finish_notMem _) τ
    finish_notMem := fun τ => by
      rw [hs, Path.cast_coe]; exact trans_mem (fun τ => B.start_notMem _) hsymm τ
    crossing_eq := ?_
    lower_eq := ?_
    fixed_notMem := ?_ }⟩
  · refine (congrArg (fun q => FundamentalGroup.fromPath (pmk q)) (?_ : _ =
      ((p.trans B.finish.symm).trans B.across.symm).trans (B.start.symm.trans p.symm))).trans ?_
    · exact Path.ext (funext fun τ => by simp [Path.trans_apply, Path.symm_apply])
    rw [fromPath_mk_lengthened, fromPath_mk_symm, hp]
    rw [show FundamentalGroup.fromPath (pmk ((B.finish.symm.trans B.across.symm).trans
          B.start.symm)) =
        (FundamentalGroup.fromPath (pmk ((B.start.trans B.across).trans B.finish)))⁻¹ by
        rw [← fromPath_mk_symm]
        simp [Path.Homotopic.Quotient.mk_trans, Path.trans_symm,
          Path.Homotopic.Quotient.trans_assoc], B.crossing_eq]
    have e : mergeHandles i j x (j, 1) = x (j, 1) * (x (i, 0))⁻¹ * (x (j, 1))⁻¹ := by
      simp [mergeHandles]
    show (x (j, 1))⁻¹ * (mergeHandles i j x (j, 1))⁻¹ * x (j, 1) = x (i, 0)
    rw [e]; group
  · set Y := FundamentalGroup.fromPath (pmk ((B.start.trans B.across).trans B.finish)) with hY
    set L := FundamentalGroup.fromPath (pmk ((B.start.trans B.lower).trans B.start.symm)) with hL
    refine (congrArg (fun q => FundamentalGroup.fromPath (pmk q)) (?_ : _ =
      ((p.trans B.finish.symm).trans (B.sideLoop 1)).trans (p.trans B.finish.symm).symm)).trans ?_
    · exact Path.ext (funext fun τ => by simp [Path.trans_apply, Path.symm_apply])
    rw [Path.trans_symm, Path.symm_symm, fromPath_mk_lengthened, fromPath_mk_symm, hp]
    have e : FundamentalGroup.fromPath (pmk ((B.finish.symm.trans (B.sideLoop 1)).trans B.finish)) =
        Y * L⁻¹ * Y⁻¹ := by
      rw [hY, hL, ← fromPath_mk_symm, ← fromPath_mk_symm, ← fromPath_mk_trans,
        ← fromPath_mk_trans]
      simp only [Path.Homotopic.Quotient.mk_trans, mk_sideLoop, Path.trans_symm, Path.symm_symm,
        Path.Homotopic.Quotient.mk_symm, Path.Homotopic.Quotient.trans_assoc]
      simp [← Path.Homotopic.Quotient.trans_assoc (pmk B.start).symm]
    have e' : mergeHandles i j x (j, 1) = x (j, 1) * (x (i, 0))⁻¹ * (x (j, 1))⁻¹ := by
      simp [mergeHandles]
    rw [e, hY, hL, B.crossing_eq, B.lower_eq, curveValue_mergeHandles hij]
    simp only [TwistCurve.crossingIndex]
    rw [e']
    group
  · intro y hy
    show y ∈ loopsIn (A := (innerStrip (B.band ∘ turnParam κ))ᶜ) (hs ▸ B.base_notMem_innerStrip)
    simp only [hs]
    show y ∈ B.offStrip
    have hb : x (j, 1) ∈ B.offStrip := ⟨p, hp, hpA⟩
    have hd : x (i, 0) * x (j, 0) ∈ B.offStrip :=
      B.fixedElements_subset ⟨(i, 0), by simp, by simp [mergeHandles, hne]⟩
    rcases hy with ⟨q, ⟨hqi, hqj⟩, rfl⟩ | rfl | rfl | rfl
    · refine B.fixedElements_subset ⟨q, fun h => hqj (congrArg Prod.fst h), ?_⟩
      obtain ⟨k, l⟩ := q
      simp only at hqi hqj
      simp [mergeHandles, hqi, hqj]
    · exact hb
    · set e := mergeHandles i j x (j, 0) with he
      have hX : e ∈ B.offStrip := B.fixedElements_subset ⟨(j, 0), by simp, he.symm⟩
      have key : x (i, 0) * x (i, 1) * (x (i, 0))⁻¹ = x (i, 0) * x (j, 0) * x (j, 1) *
          (x (i, 0) * x (j, 0))⁻¹ * ((x (j, 1))⁻¹ * e * x (j, 1)) := by
        have e1 : e = x (j, 1) * x (i, 0) * (mixValue i j x)⁻¹ * (x (i, 0))⁻¹ * (x (j, 1))⁻¹ := by
          simp [he, mergeHandles]
        rw [e1, mixValue]; group
      rw [key]
      exact B.offStrip.mul_mem (B.offStrip.mul_mem (B.offStrip.mul_mem hd hb)
        (B.offStrip.inv_mem hd)) (B.offStrip.mul_mem (B.offStrip.mul_mem (B.offStrip.inv_mem hb)
        hX) hb)
    · exact hd

/-- A diffeomorphism carries a band to one for the images of the generators. -/
theorem nonempty_map {S' : Type*} [TopologicalSpace S']
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S'] {y₀ : S'} {T : TwistCurve g}
    (B : TwistBand x₀ x T) (F : S ≃ₘ⟮𝓡 2, 𝓡 2⟯ S') (h : F x₀ = y₀) :
    Nonempty (TwistBand y₀
      (fun k => FundamentalGroup.mapOfEq ⟨F, F.continuous⟩ h (x k)) T) := by
  have hF : Continuous F := F.continuous
  subst h
  have hs : innerStrip (F ∘ B.band) = F '' innerStrip B.band := image_comp F B.band _
  have hmem : ∀ s : S, F s ∈ innerStrip (F ∘ B.band) ↔ s ∈ innerStrip B.band := fun s => by
    rw [hs]; exact F.injective.mem_set_image
  set φ := FundamentalGroup.mapOfEq (⟨F, hF⟩ : C(S, S')) (rfl : F x₀ = F x₀)
  refine ⟨{
    band := F ∘ B.band
    isLocalDiffeomorph := fun p =>
      IsLocalDiffeomorph.comp F.isLocalDiffeomorph B.isLocalDiffeomorph p
    periodic := fun u τ => congrArg F (B.periodic u τ)
    injective_mod := fun p p' e => B.injective_mod p p' (F.injective e)
    base_notMem := by
      rw [image_comp, show (F : S → S') = F.toHomeomorph from rfl,
        ← F.toHomeomorph.image_closure]
      exact fun hmem => B.base_notMem (F.injective.mem_set_image.1 hmem)
    start := B.start.map hF
    across := B.across.map hF
    across_apply := fun τ => congrArg F (B.across_apply τ)
    lower := B.lower.map hF
    lower_apply := fun τ => congrArg F (B.lower_apply τ)
    finish := B.finish.map hF
    start_notMem := fun τ => (hmem _).not.2 (B.start_notMem τ)
    finish_notMem := fun τ => (hmem _).not.2 (B.finish_notMem τ)
    crossing_eq := ?_
    lower_eq := ?_
    fixed_notMem := ?_ }⟩
  · rw [← Path.map_trans, ← Path.map_trans, ← B.crossing_eq]
    exact (fromPath_mk_map hF _).symm
  · rw [show (B.start.map hF).symm = B.start.symm.map hF from rfl, ← Path.map_trans,
      ← Path.map_trans]
    refine ((fromPath_mk_map hF _).symm.trans
      (congrArg φ B.lower_eq)).trans ?_
    exact map_curveValue φ T x
  · intro y hy
    obtain ⟨y, hy', rfl⟩ := (T.map_fixedElements φ x).le hy
    obtain ⟨p, rfl, hp⟩ := B.fixed_notMem y hy'
    exact ⟨p.map hF, (fromPath_mk_map hF p).symm,
      fun τ => (hmem _).not.2 (hp τ)⟩

end TwistBand

end FarTopology.InstantonClosed.Casson

end
