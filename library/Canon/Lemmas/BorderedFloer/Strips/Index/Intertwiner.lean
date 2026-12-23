/-
Pushing a system of strips down to one strip.
-/
import Canon.Lemmas.BorderedFloer.Strips.Index.Component
import Canon.Lemmas.BorderedFloer.Strips.Linear.System

/-!
# Intertwiners

Let the charts of a system of strips be read over one strip by maps `T`, and let fields `M` turn
maps `c` of the strip with `g` values into families `M · (c ∘ T)` fixed by the system.  If near
almost every point of the strip the fields can be undone by transfers, the two operators
`c ↦ M · (c ∘ T)` on sections and `η ↦ M · (conj T' η ∘ T)` on classes are injective, and the
second has dense range.  This is the push forward of a bundle along a branched map.

## Main definitions

* `BorderedFloer.Strips.Index.pullFun`, `BorderedFloer.Strips.Index.pullConj`: the pulled maps.
* `BorderedFloer.Strips.Index.push`: maps undoing them.
* `BorderedFloer.Strips.Index.Intertwiner`: the data.

## Main results

* `BorderedFloer.Strips.Index.Intertwiner.exists_pullSection`,
  `BorderedFloer.Strips.Index.Intertwiner.exists_pullValue`: the operators, chart by chart.
-/

open scoped ENNReal ContDiff Topology ComplexConjugate
open MeasureTheory Set Filter FloerAnalysis HeegaardFloer
open Complex (equivRealProdCLM)

noncomputable section

namespace BorderedFloer.Strips.Index

open Linear

variable {g : ℕ} {ι : Type*} [Fintype ι] {n : ℕ}

/-- A map read by `T` and changed by the field `M`. -/
def pullFun (T : ℂ → ℂ) (M : ℝ × ℝ → (Fin g → ℂ) →L[ℝ] (Fin 1 → ℂ))
    (c : ℝ × ℝ → Fin g → ℂ) (x : ℝ × ℝ) : Fin 1 → ℂ :=
  M x (c (holoMap T x))

/-- A form of type `(0, 1)` read by `T` and changed by the field `M`. -/
def pullConj (T : ℂ → ℂ) (M : ℝ × ℝ → (Fin g → ℂ) →L[ℝ] (Fin 1 → ℂ))
    (c : ℝ × ℝ → Fin g → ℂ) (x : ℝ × ℝ) : Fin 1 → ℂ :=
  M x (conj (deriv T (equivRealProdCLM.symm x)) • c (holoMap T x))

/-- The map of the strip made by transfers from a family. -/
def push (src : Fin n → ι) (ρ : Fin n → Transfer g) (f : ι → ℝ × ℝ → Fin 1 → ℂ) (y : ℝ × ℝ) :
    Fin g → ℂ :=
  ∑ l, (ρ l).mult y (pad g (f (src l) (holoMap (ρ l).map y)))

/-- A family of maps fixed by a system at all points of the strip. -/
def IsFixed (S : GluingSystem ι 1) (f : ι → ℝ × ℝ → Fin 1 → ℂ) : Prop :=
  ∀ k, ∀ x ∈ strip, ∑ i, (S.glue k i).mult x (f i (holoMap (S.glue k i).map x)) = f k x

/-- Cut-off functions of compact support in the open strip that are one near a finite set. -/
structure IsCutoff (B : Finset (ℝ × ℝ)) (χ : ℝ × ℝ → ℝ) : Prop where
  /-- It is smooth. -/
  smooth : ContDiff ℝ ∞ χ
  /-- Its support is compact. -/
  compact : HasCompactSupport χ
  /-- It lies in the open strip. -/
  support_subset : tsupport χ ⊆ interior strip
  /-- It is one near the set. -/
  eventually_one : ∀ b ∈ B, ∀ᶠ y in 𝓝 b, χ y = 1

/-- Fields over readings of the charts of a system of strips that push it down to one strip with
`g` values, off a finite set of singular values. -/
structure Intertwiner (S S' : GluingSystem ι 1) (g : ℕ) where
  /-- The singular values. -/
  sing : Finset (ℝ × ℝ)
  /-- They lie in the open strip. -/
  sing_subset : ↑sing ⊆ interior strip
  /-- The readings. -/
  read : ι → ℂ → ℂ
  /-- They are measurable. -/
  measurable_read : ∀ k, Measurable (read k)
  /-- The fields. -/
  field : ι → ℝ × ℝ → (Fin g → ℂ) →L[ℝ] (Fin 1 → ℂ)
  /-- A reading is the identity, with a bounded field real on the edges, or it is branched. -/
  kind : ∀ k, (read k = id ∧ ContDiff ℝ ∞ (field k) ∧ (∃ C, ∀ x ∈ strip,
      ‖field k x‖ ≤ C ∧ ‖fderiv ℝ (field k) x‖ ≤ C) ∧
      ∀ x ∈ strip, x.1 = 0 ∨ x.1 = 1 → ∀ v ∈ CR.realSubspace g,
        field k x v ∈ CR.realSubspace 1) ∨
    ∃ σ : BranchPull g 1, σ.map = read k ∧ σ.mult = field k
  /-- Pulled maps are fixed. -/
  fixed : ∀ c, IsFixed S fun k => pullFun (read k) (field k) c
  /-- Pulled forms are fixed. -/
  fixed' : ∀ c, IsFixed S' fun k => pullConj (read k) (field k) c
  /-- The transfers of forms keep the value over the strip. -/
  compat : ∀ k i, ∀ x ∈ strip, (S'.glue k i).mult x ≠ 0 →
    holoMap (read i) (holoMap (S'.glue k i).map x) = holoMap (read k) x
  /-- The singular fibres are null. -/
  null : ∀ k, ∀ᵐ x ∂(volume : Measure (ℝ × ℝ)).restrict strip,
    holoMap (read k) x ∈ sing → ∀ i, (S'.glue k i).mult x = 0
  /-- Off the singular values the fields are undone by transfers. -/
  recon : ∀ χ, IsCutoff sing χ → ∃ (n : ℕ) (src : Fin n → ι) (ρ σ : Fin n → Transfer g),
    (∀ c, ∀ x ∈ strip, push src ρ (fun k => pullFun (read k) (field k) c) x = (1 - χ x) • c x) ∧
    (∀ c, ∀ x ∈ strip, push src σ (fun k => pullConj (read k) (field k) c) x = (1 - χ x) • c x) ∧
    (∀ f, IsFixed S f → ∀ k, ∀ x ∈ strip,
      pullFun (read k) (field k) (push src ρ f) x = (1 - χ (holoMap (read k) x)) • f k x) ∧
    ∀ f, IsFixed S' f → ∀ k, ∀ x ∈ strip,
      pullConj (read k) (field k) (push src σ f) x = (1 - χ (holoMap (read k) x)) • f k x

namespace Intertwiner

variable {S S' : GluingSystem ι 1} (I : Intertwiner S S' g) {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- A transfer by the identity. -/
def idTransfer {k : ι} (h : ContDiff ℝ ∞ (I.field k)) {C : ℝ}
    (hC : ∀ x ∈ strip, ‖I.field k x‖ ≤ C ∧ ‖fderiv ℝ (I.field k) x‖ ≤ C)
    (hr : ∀ x ∈ strip, x.1 = 0 ∨ x.1 = 1 → ∀ v ∈ CR.realSubspace g,
      I.field k x v ∈ CR.realSubspace 1) : Transfer g where
  map := OpenPartialHomeomorph.refl ℂ
  differentiableOn := differentiableOn_id
  differentiableOn_symm := differentiableOn_id
  mem_open_iff _ _ := Iff.rfl
  mem_closed_iff _ _ := Iff.rfl
  mult x := (pad g).comp (I.field k x)
  smooth := contDiff_const.clm_comp h
  support_subset _ _ := mem_univ _
  real x hx he v hv := pad_mem_realSubspace (hr x hx he v hv)
  bound := max (‖pad g‖ * max C 0) 2
  bounded x hx := by
    have hd : fderiv ℝ (fun x => (pad g).comp (I.field k x)) x =
        ((ContinuousLinearMap.compL ℝ (Fin g → ℂ) (Fin 1 → ℂ) (Fin g → ℂ)) (pad g)).comp
          (fderiv ℝ (I.field k) x) :=
      (((ContinuousLinearMap.compL ℝ (Fin g → ℂ) (Fin 1 → ℂ) (Fin g → ℂ))
        (pad g)).hasFDerivAt.comp x (h.differentiable (by simp) x).hasFDerivAt).fderiv
    have hid : deriv (OpenPartialHomeomorph.refl ℂ) (equivRealProdCLM.symm x) = 1 :=
      deriv_id _
    refine ⟨((ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_left
      ((hC x hx.2).1.trans (le_max_left _ _)) (norm_nonneg _))).trans (le_max_left _ _), ?_, ?_, ?_⟩
    · rw [hd]
      refine ContinuousLinearMap.opNorm_le_bound _ (le_max_of_le_right zero_le_two) fun v => ?_
      refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
      refine (mul_le_mul_of_nonneg_left (((fderiv ℝ (I.field k) x).le_opNorm v).trans
        (mul_le_mul_of_nonneg_right ((hC x hx.2).2.trans (le_max_left C 0)) (norm_nonneg _)))
        (norm_nonneg _)).trans ?_
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
    · rw [hid, norm_one]
      exact lt_of_lt_of_le one_lt_two (le_max_right _ _)
    · rw [hid, norm_one, mul_one]
      exact lt_of_lt_of_le one_lt_two (le_max_right _ _)

/-- Where a field does not vanish the reading has values in the strip. -/
theorem holoMap_mem_strip {k : ι} {x : ℝ × ℝ} (hx : x ∈ strip) (hM : I.field k x ≠ 0) :
    holoMap (I.read k) x ∈ strip := by
  rcases I.kind k with ⟨hT, -⟩ | ⟨σ, hmap, hmult⟩
  · simpa [hT, holoMap] using hx
  · rw [← hmap]
    refine σ.holoMap_mem (σ.support_subset x (subset_tsupport _ ?_))
    rwa [hmult]

/-- Pulled maps depend only on the values on the strip. -/
theorem pullFun_congr {c c' : ℝ × ℝ → Fin g → ℂ} (h : EqOn c c' strip) (k : ι) {x : ℝ × ℝ}
    (hx : x ∈ strip) :
    pullFun (I.read k) (I.field k) c x = pullFun (I.read k) (I.field k) c' x := by
  by_cases hM : I.field k x = 0
  · simp [pullFun, hM]
  · rw [pullFun, pullFun, h (I.holoMap_mem_strip hx hM)]

/-- **The pull of sections in one chart.** -/
theorem exists_pullSection (hg : 0 < g) (hp : 2 < p) (hp' : p ≠ ⊤) (k : ι) :
    ∃ P : TR.StripSections g p →L[ℝ] TR.StripSections 1 p, ∀ ξ, ∀ x ∈ strip,
      CR.rep (P ξ) x = pullFun (I.read k) (I.field k) (CR.rep ξ) x := by
  rcases I.kind k with ⟨hT, hs, ⟨C, hC⟩, hr⟩ | ⟨σ, hmap, hmult⟩
  · set τ := I.idTransfer hs hC hr
    obtain ⟨L, hL, -⟩ := exists_postComp (p := p) hp hp' (head hg)
      fun z hz => head_mem_realSubspace hg hz
    refine ⟨L.comp (τ.pullSection p), fun ξ x hx => ?_⟩
    rw [ContinuousLinearMap.comp_apply, hL _ x hx, τ.rep_pullSection hp' ξ hx]
    exact (head_pad hg _).trans (by rw [pullFun, hT]; rfl)
  · obtain ⟨P, hP, -⟩ := σ.exists_sectionPull (p := p) hp hp'
    exact ⟨P, fun ξ x hx => by rw [hP ξ x hx, hmap, hmult]; rfl⟩

/-- **The pull of forms in one chart.** -/
theorem exists_pullValue (hg : 0 < g) (hp : 2 < p) (hp' : p ≠ ⊤) (k : ι) :
    ∃ P : Lp (Fin g → ℂ) p (volume.restrict strip) →L[ℝ]
        Lp (Fin 1 → ℂ) p (volume.restrict strip), ∀ η,
      P η =ᵐ[volume.restrict strip] pullConj (I.read k) (I.field k) η := by
  rcases I.kind k with ⟨hT, hs, ⟨C, hC⟩, hr⟩ | ⟨σ, hmap, hmult⟩
  · set τ := I.idTransfer hs hC hr
    refine ⟨((head hg).compLpL p (volume.restrict strip)).comp (τ.pullValue p), fun η => ?_⟩
    filter_upwards [(head hg).coeFn_compLpL (τ.pullValue p η), τ.coeFn_pullValue hp' η]
      with x hx hx'
    refine hx.trans ((congrArg (head hg) hx').trans ((head_pad hg _).trans ?_))
    rw [pullConj, hT, deriv_id, map_one, one_smul]
    rfl
  · obtain ⟨Bm, hBm⟩ := σ.compact.exists_bound_of_continuousOn σ.smooth.continuous.continuousOn
    let M : ℝ × ℝ → (Fin g → ℂ) →L[ℝ] (Fin 1 → ℂ) := fun x => (σ.mult x).comp
      (conj (deriv σ.map (equivRealProdCLM.symm x)) •
        ContinuousLinearMap.id ℝ (Fin g → ℂ))
    have hM : ContinuousOn M {x | equivRealProdCLM.symm x ∈ σ.source} :=
      σ.smooth.continuous.continuousOn.clm_comp
        ((Complex.continuous_conj.comp_continuousOn σ.continuousOn_deriv).smul continuousOn_const)
    have hM0 : ∀ x ∉ tsupport σ.mult, M x = 0 := fun x hx => by
      simp [M, image_eq_zero_of_notMem_tsupport hx]
    have hC : ∀ x ∈ tsupport σ.mult,
        ‖M x‖ ≤ Bm * ‖deriv σ.map (equivRealProdCLM.symm x)‖ := fun x hx => by
      refine (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul (hBm x hx) ?_
        (norm_nonneg _) ((norm_nonneg _).trans (hBm x hx)))
      rw [norm_smul, RCLike.norm_conj]
      exact mul_le_of_le_one_right (norm_nonneg _) ContinuousLinearMap.norm_id_le
    obtain ⟨P, hP⟩ := σ.exists_weightedPull (p := p) hp.le hp' hM hM0 hC
    refine ⟨P, fun η => (hP η).trans (Eventually.of_forall fun x => ?_)⟩
    simp [M, pullConj, hmap, hmult]

end Intertwiner

end BorderedFloer.Strips.Index
