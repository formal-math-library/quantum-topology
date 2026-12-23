/-
Recognising the open cone on a compact space.
-/
import Canon.Lemmas.Topology.CompactQuotient
import Canon.Lemmas.Topology.OpenCone
import Mathlib.Topology.LocalAtTarget

/-!
# Recognising open cones

The open cone on a non-empty space `L` is the quotient of `[0, ∞) × L` in which `{0} × L` becomes
the apex.  If `L` is compact, a continuous map from `L × [0, 1]` to a Hausdorff space that
identifies the points of `L × {0}` and no others takes each `L × [0, r)` onto an open cone.
-/

open Set Topology
open scoped NNReal

namespace ComparisonTheorems.IdealTriangulation

variable {L M : Type*} [TopologicalSpace L] [TopologicalSpace M]

/-- The open cone on a non-empty space `L` is a quotient space of `[0, ∞) × L`. -/
theorem isQuotientMap_openConeMk [Nonempty L] :
    IsQuotientMap fun p : ℝ≥0 × L => OpenCone.mk p.1 p.2 := by
  refine (isQuotientMap_iff _).2 ⟨isCoinducing_iff.2 fun U => OpenCone.isOpen_iff.symm, fun c => ?_⟩
  rcases OpenCone.eq_apex_or_eq_mk c with rfl | ⟨t, x, -, rfl⟩
  · exact ⟨(0, Classical.arbitrary L), OpenCone.mk_zero _⟩
  · exact ⟨(t, x), rfl⟩

/-- A continuous map `g` from `L × [0, 1]` to a Hausdorff space, where `L` is compact, that
identifies the points of `L × {0}` and no others, takes `L × [0, r)` onto an open cone on `L`. -/
theorem exists_homeomorph_openCone [CompactSpace L] [Nonempty L] [T2Space M]
    {g : L × Icc (0 : ℝ) 1 → M} (hg : Continuous g)
    (h : ∀ a b, g a = g b ↔ a = b ∨ ((a.2 : ℝ) = 0 ∧ (b.2 : ℝ) = 0)) {r : ℝ} (h0 : 0 < r)
    (h1 : r ≤ 1) {V : Set M} (hV : V = g '' {a | (a.2 : ℝ) < r}) :
    ∃ e : V ≃ₜ OpenCone L, ∀ (a : V) (x : L), (a : M) = g (x, ⟨0, by simp⟩) →
      e a = OpenCone.apex := by
  have hpre : ∀ a, g a ∈ V ↔ (a.2 : ℝ) < r := fun a => by
    rw [hV]
    refine ⟨?_, fun ha => ⟨a, ha, rfl⟩⟩
    rintro ⟨b, hb, hab⟩
    rcases (h b a).1 hab with rfl | ⟨-, ha⟩
    · exact hb
    · exact ha.trans_lt h0
  have hlt : ∀ t : ℝ≥0, r * (t / (1 + t)) < r := fun t =>
    mul_lt_of_lt_one_right h0 ((div_lt_one (by positivity)).2 (lt_one_add _))
  -- the heights below `r` are the radii
  let σ : ℝ≥0 × L ≃ₜ g ⁻¹' V :=
    { toFun := fun p => ⟨(p.2, ⟨r * (p.1 / (1 + p.1)), by positivity, ((hlt p.1).trans_le h1).le⟩),
        (hpre _).2 (hlt p.1)⟩
      invFun := fun a => (⟨a.1.2 / (r - a.1.2),
        div_nonneg a.1.2.2.1 (sub_nonneg.2 ((hpre _).1 a.2).le)⟩, a.1.1)
      left_inv := fun p => by
        refine Prod.ext (NNReal.eq ?_) rfl
        have : (1 + p.1 : ℝ) ≠ 0 := by positivity
        change r * (p.1 / (1 + p.1)) / (r - r * (p.1 / (1 + p.1))) = (p.1 : ℝ)
        have h2 : r - r * (p.1 / (1 + p.1)) = r / (1 + p.1) := by
          field_simp
          ring
        rw [h2]
        field_simp
      right_inv := fun a => by
        refine Subtype.ext (Prod.ext rfl (Subtype.ext ?_))
        have h2 : r - (a.1.2 : ℝ) ≠ 0 := (sub_pos.2 ((hpre _).1 a.2)).ne'
        change r * (a.1.2 / (r - a.1.2) / (1 + a.1.2 / (r - a.1.2))) = (a.1.2 : ℝ)
        have h3 : 1 + (a.1.2 : ℝ) / (r - a.1.2) = r / (r - a.1.2) := by
          field_simp
          ring
        rw [h3]
        field_simp
      continuous_toFun := by
        refine Continuous.subtype_mk (continuous_snd.prodMk (Continuous.subtype_mk ?_ _)) _
        have h2 : Continuous fun p : ℝ≥0 × L => (p.1 : ℝ) :=
          NNReal.continuous_coe.comp continuous_fst
        exact continuous_const.mul (h2.div (continuous_const.add h2) fun p => by positivity)
      continuous_invFun := by
        have h2 : Continuous fun a : g ⁻¹' V => (a.1.2 : ℝ) :=
          continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)
        refine Continuous.prodMk (Continuous.subtype_mk (h2.div (continuous_const.sub h2) fun a =>
          (sub_pos.2 ((hpre _).1 a.2)).ne') _) (continuous_fst.comp continuous_subtype_val) }
  have hq : IsQuotientMap (V.restrictPreimage g) := by
    refine (hg.isClosedMap.restrictPreimage V).isQuotientMap (hg.restrictPreimage) ?_
    rintro ⟨y, hy⟩
    obtain ⟨a, ha, rfl⟩ := hV ▸ hy
    exact ⟨⟨a, hy⟩, rfl⟩
  have hker : ∀ p q : ℝ≥0 × L, (V.restrictPreimage g ∘ σ) p = (V.restrictPreimage g ∘ σ) q ↔
      OpenCone.mk p.1 p.2 = OpenCone.mk q.1 q.2 := fun p q => by
    have h2 : ∀ p, ((σ p).1.2 : ℝ) = 0 ↔ p.1 = 0 := fun p => by
      have : (1 + p.1 : ℝ) ≠ 0 := by positivity
      change r * (p.1 / (1 + p.1)) = (0 : ℝ) ↔ _
      simp [h0.ne', this]
    rw [OpenCone.mk_eq_mk_iff, ← Prod.ext_iff, ← h2, ← h2, ← σ.injective.eq_iff, Subtype.ext_iff]
    exact (h _ _).trans (or_congr_left Subtype.ext_iff.symm)
  refine ⟨(hq.comp σ.isQuotientMap).homeomorphOfKerEq isQuotientMap_openConeMk hker,
    fun a x hax => ?_⟩
  have h2 : a = (V.restrictPreimage g ∘ σ) (0, x) := by
    refine Subtype.ext (hax.trans ?_)
    change g _ = g _
    congr 1
    refine Prod.ext rfl (Subtype.ext ?_)
    change (0 : ℝ) = r * ((0 : ℝ≥0) / (1 + (0 : ℝ≥0)))
    simp
  rw [h2, IsQuotientMap.homeomorphOfKerEq_apply]
  exact OpenCone.mk_zero x

end ComparisonTheorems.IdealTriangulation
