import Canon.Geometry.Manifold.Bordism.CobordismCategory.Construction.Defs
import Canon.Geometry.Manifold.Bordism.CobordismCategory.Construction.EmptyEnd
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.RingTheory.Etale.Weakly
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.RingTheory.TotallySplit
import Mathlib.Topology.Compactness.Paracompact

noncomputable section
open Set Topology Manifold ClosedOrientedManifold
open scoped Manifold ContDiff
universe u
local notation "𝓑" n:max => ModelWithCorners.prod (𝓡 n) (𝓡∂ 1)
local notation "ℍ" n:max => ModelProd (EuclideanSpace ℝ (Fin n)) (EuclideanHalfSpace 1)
namespace BordismConstruction
variable (n : ℕ)

namespace Gluing

variable {n} {Y₀ Y₁ Y₂ : ClosedOrientedManifold.{u} n}

/-- the relation `inclOut y ~ inclIn y` on `W₁ ⊕ W₂` -/
def rel (W₁ : Cobordism Y₀ Y₁) (W₂ : Cobordism Y₁ Y₂) (a b : W₁.W ⊕ W₂.W) : Prop :=
  a = b ∨ ∃ y, (a = .inl (W₁.inclOut y) ∧ b = .inr (W₂.inclIn y)) ∨
    (a = .inr (W₂.inclIn y) ∧ b = .inl (W₁.inclOut y))

theorem inj_out (W₁ : Cobordism Y₀ Y₁) : Function.Injective W₁.inclOut :=
  W₁.isSmoothEmbedding_inclOut.isEmbedding.injective

theorem inj_in (W₂ : Cobordism Y₁ Y₂) : Function.Injective W₂.inclIn :=
  W₂.isSmoothEmbedding_inclIn.isEmbedding.injective

/-- the gluing setoid -/
def setoid (W₁ : Cobordism Y₀ Y₁) (W₂ : Cobordism Y₁ Y₂) : Setoid (W₁.W ⊕ W₂.W) where
  r := rel W₁ W₂
  iseqv := by
    refine ⟨fun a => Or.inl rfl, ?_, ?_⟩
    · rintro a b (rfl | ⟨y, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩)
      · exact Or.inl rfl
      · exact Or.inr ⟨y, Or.inr ⟨rfl, rfl⟩⟩
      · exact Or.inr ⟨y, Or.inl ⟨rfl, rfl⟩⟩
    · rintro a b c (rfl | ⟨y, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩) hbc
      · exact hbc
      · rcases hbc with rfl | ⟨y', ⟨h, rfl⟩ | ⟨h, rfl⟩⟩
        · exact Or.inr ⟨y, Or.inl ⟨rfl, rfl⟩⟩
        · cases h
        · cases inj_in W₂ (Sum.inr_injective h); exact Or.inl rfl
      · rcases hbc with rfl | ⟨y', ⟨h, rfl⟩ | ⟨h, rfl⟩⟩
        · exact Or.inr ⟨y, Or.inr ⟨rfl, rfl⟩⟩
        · cases inj_out W₁ (Sum.inl_injective h); exact Or.inl rfl
        · cases h

/-- the glued space -/
def Glue (W₁ : Cobordism Y₀ Y₁) (W₂ : Cobordism Y₁ Y₂) : Type u := Quotient (setoid W₁ W₂)

instance (W₁ : Cobordism Y₀ Y₁) (W₂ : Cobordism Y₁ Y₂) : TopologicalSpace (Glue W₁ W₂) :=
  inferInstanceAs (TopologicalSpace (Quotient (setoid W₁ W₂)))

variable (W₁ : Cobordism Y₀ Y₁) (W₂ : Cobordism Y₁ Y₂)

/-- the quotient map -/
def q : W₁.W ⊕ W₂.W → Glue W₁ W₂ := Quotient.mk (setoid W₁ W₂)

/-- the first piece -/
def j₁ (x : W₁.W) : Glue W₁ W₂ := q W₁ W₂ (.inl x)
/-- the second piece -/
def j₂ (x : W₂.W) : Glue W₁ W₂ := q W₁ W₂ (.inr x)

theorem q_eq {a b} : q W₁ W₂ a = q W₁ W₂ b ↔ rel W₁ W₂ a b := Quotient.eq

theorem isQuotientMap_q : IsQuotientMap (q W₁ W₂) := isQuotientMap_quotient_mk'

theorem continuous_q : Continuous (q W₁ W₂) := (isQuotientMap_q W₁ W₂).continuous

theorem surjective_q : Function.Surjective (q W₁ W₂) := Quotient.mk_surjective

theorem continuous_j₁ : Continuous (j₁ W₁ W₂) := (continuous_q W₁ W₂).comp continuous_inl
theorem continuous_j₂ : Continuous (j₂ W₁ W₂) := (continuous_q W₁ W₂).comp continuous_inr

theorem j₁_injective : Function.Injective (j₁ W₁ W₂) := fun a b h => by
  rcases (q_eq W₁ W₂).1 h with h | ⟨y, ⟨_, h⟩ | ⟨h, _⟩⟩
  · exact Sum.inl_injective h
  · cases h
  · cases h

theorem j₂_injective : Function.Injective (j₂ W₁ W₂) := fun a b h => by
  rcases (q_eq W₁ W₂).1 h with h | ⟨y, ⟨h, _⟩ | ⟨_, h⟩⟩
  · exact Sum.inr_injective h
  · cases h
  · cases h

theorem seam : j₁ W₁ W₂ ∘ W₁.inclOut = j₂ W₁ W₂ ∘ W₂.inclIn := funext fun y =>
  (q_eq W₁ W₂).2 (Or.inr ⟨y, Or.inl ⟨rfl, rfl⟩⟩)

theorem range_union : range (j₁ W₁ W₂) ∪ range (j₂ W₁ W₂) = univ := by
  refine eq_univ_of_forall fun p => ?_
  obtain ⟨a | a, rfl⟩ := surjective_q W₁ W₂ p
  · exact Or.inl ⟨a, rfl⟩
  · exact Or.inr ⟨a, rfl⟩

theorem j₁_eq_j₂ {a b} :
    j₁ W₁ W₂ a = j₂ W₁ W₂ b ↔ ∃ y, a = W₁.inclOut y ∧ b = W₂.inclIn y := by
  constructor
  · intro h
    rcases (q_eq W₁ W₂).1 h with h | ⟨y, ⟨h1, h2⟩ | ⟨h1, _⟩⟩
    · cases h
    · exact ⟨y, Sum.inl_injective h1, Sum.inr_injective h2⟩
    · cases h1
  · rintro ⟨y, rfl, rfl⟩; exact congrFun (seam W₁ W₂) y

theorem range_inter :
    range (j₁ W₁ W₂) ∩ range (j₂ W₁ W₂) = range (j₁ W₁ W₂ ∘ W₁.inclOut) := by
  ext p; constructor
  · rintro ⟨⟨a, rfl⟩, ⟨b, hb⟩⟩
    obtain ⟨y, rfl, -⟩ := (j₁_eq_j₂ W₁ W₂).1 hb.symm
    exact ⟨y, rfl⟩
  · rintro ⟨y, rfl⟩
    exact ⟨⟨_, rfl⟩, ⟨W₂.inclIn y, (congrFun (seam W₁ W₂) y).symm⟩⟩

instance : CompactSpace (Glue W₁ W₂) :=
  ⟨by rw [← (surjective_q W₁ W₂).range_eq]; exact isCompact_range (continuous_q W₁ W₂)⟩

theorem preimage_image_q (C : Set (W₁.W ⊕ W₂.W)) :
    q W₁ W₂ ⁻¹' (q W₁ W₂ '' C) = C ∪ Sum.inr '' (W₂.inclIn '' (W₁.inclOut ⁻¹' (Sum.inl ⁻¹' C)))
      ∪ Sum.inl '' (W₁.inclOut '' (W₂.inclIn ⁻¹' (Sum.inr ⁻¹' C))) := by
  ext x; constructor
  · rintro ⟨c, hc, h⟩
    rcases (q_eq W₁ W₂).1 h with rfl | ⟨y, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact Or.inl (Or.inl hc)
    · exact Or.inl (Or.inr ⟨_, ⟨y, hc, rfl⟩, rfl⟩)
    · exact Or.inr ⟨_, ⟨y, hc, rfl⟩, rfl⟩
  · rintro ((hx | ⟨_, ⟨y, hy, rfl⟩, rfl⟩) | ⟨_, ⟨y, hy, rfl⟩, rfl⟩)
    · exact ⟨x, hx, rfl⟩
    · exact ⟨_, hy, (q_eq W₁ W₂).2 (Or.inr ⟨y, Or.inl ⟨rfl, rfl⟩⟩)⟩
    · exact ⟨_, hy, (q_eq W₁ W₂).2 (Or.inr ⟨y, Or.inr ⟨rfl, rfl⟩⟩)⟩

theorem isClosed_sat {C : Set (W₁.W ⊕ W₂.W)} (hC : IsClosed C) :
    IsClosed (q W₁ W₂ ⁻¹' (q W₁ W₂ '' C)) := by
  rw [preimage_image_q]
  have e₁ := W₁.isSmoothEmbedding_inclOut.isEmbedding.continuous
  have e₂ := W₂.isSmoothEmbedding_inclIn.isEmbedding.continuous
  refine (hC.union ?_).union ?_
  · exact isClosedMap_inr _ (((hC.preimage continuous_inl).preimage e₁).isCompact.image
      e₂).isClosed
  · exact isClosedMap_inl _ (((hC.preimage continuous_inr).preimage e₂).isCompact.image
      e₁).isClosed

theorem isClosedMap_q : IsClosedMap (q W₁ W₂) := fun _ hC =>
  (isQuotientMap_q W₁ W₂).isClosed_preimage.1 (isClosed_sat W₁ W₂ hC)

instance : T2Space (Glue W₁ W₂) := by
  refine ⟨fun p p' hne => ?_⟩
  obtain ⟨a, rfl⟩ := surjective_q W₁ W₂ p
  obtain ⟨a', rfl⟩ := surjective_q W₁ W₂ p'
  have hF := isClosed_sat W₁ W₂ (isClosed_singleton (x := a))
  have hF' := isClosed_sat W₁ W₂ (isClosed_singleton (x := a'))
  have hd : Disjoint (q W₁ W₂ ⁻¹' (q W₁ W₂ '' {a})) (q W₁ W₂ ⁻¹' (q W₁ W₂ '' {a'})) := by
    rw [Set.disjoint_left]
    rintro x ⟨_, rfl, hx⟩ ⟨_, rfl, hx'⟩
    exact hne (hx.trans hx'.symm)
  obtain ⟨U, V, hU, hV, hFU, hFV, hUV⟩ := normal_separation hF hF' hd
  refine ⟨(q W₁ W₂ '' Uᶜ)ᶜ, (q W₁ W₂ '' Vᶜ)ᶜ,
    (isClosedMap_q W₁ W₂ _ hU.isClosed_compl).isOpen_compl,
    (isClosedMap_q W₁ W₂ _ hV.isClosed_compl).isOpen_compl, ?_, ?_, ?_⟩
  · rintro ⟨x, hx, hxa⟩
    exact hx (hFU ⟨a, rfl, hxa.symm⟩)
  · rintro ⟨x, hx, hxa⟩
    exact hx (hFV ⟨a', rfl, hxa.symm⟩)
  · rw [Set.disjoint_left]
    intro z hz hz'
    obtain ⟨x, rfl⟩ := surjective_q W₁ W₂ z
    have hxU : x ∈ U := by_contra fun h => hz ⟨x, h, rfl⟩
    have hxV : x ∈ V := by_contra fun h => hz' ⟨x, h, rfl⟩
    exact Set.disjoint_left.1 hUV hxU hxV

theorem isClosedEmbedding_j₁ : IsClosedEmbedding (j₁ W₁ W₂) :=
  (continuous_j₁ W₁ W₂).isClosedEmbedding (j₁_injective W₁ W₂)

theorem isClosedEmbedding_j₂ : IsClosedEmbedding (j₂ W₁ W₂) :=
  (continuous_j₂ W₁ W₂).isClosedEmbedding (j₂_injective W₁ W₂)

theorem hp_coord (t : ℝ) : (hp t).1 0 = |t| := by simp [hp]

theorem hp_neg_coord (s : EuclideanHalfSpace 1) : hp (-(s.1 0)) = s := by
  apply Subtype.ext
  ext i
  fin_cases i
  simp [hp, abs_of_nonneg s.2]

theorem hp_zero : hp 0 = 0 := by
  apply Subtype.ext; ext i; fin_cases i; simp [hp]; rfl

theorem hp_eq_zero {t : ℝ} (h : hp t = 0) : t = 0 := by
  have := congrArg (fun s : EuclideanHalfSpace 1 => s.1 0) h
  simp only [hp_coord] at this
  exact abs_eq_zero.1 (this.trans rfl)

theorem continuous_hp : Continuous hp := by
  refine Continuous.subtype_mk ?_ _
  exact (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => by
    by_cases h : i = 0 <;> simp [h] <;> first | exact continuous_abs | exact continuous_const)

section charts

/-- `W₁` minus its outgoing end -/
def O₁ : Set W₁.W := (range W₁.inclOut)ᶜ
/-- `W₂` minus its incoming end -/
def O₂ : Set W₂.W := (range W₂.inclIn)ᶜ

theorem isOpen_O₁ : IsOpen (O₁ W₁) :=
  (isCompact_range W₁.isSmoothEmbedding_inclOut.isEmbedding.continuous).isClosed.isOpen_compl

theorem isOpen_O₂ : IsOpen (O₂ W₂) :=
  (isCompact_range W₂.isSmoothEmbedding_inclIn.isEmbedding.continuous).isClosed.isOpen_compl

theorem isOpen_j₁_image {V : Set W₁.W} (hV : IsOpen V) (hVO : V ⊆ O₁ W₁) :
    IsOpen (j₁ W₁ W₂ '' V) := by
  rw [← (isQuotientMap_q W₁ W₂).isOpen_preimage, isOpen_sum_iff]
  constructor
  · convert hV using 1
    ext w; exact (j₁_injective W₁ W₂).mem_set_image
  · convert isOpen_empty using 1
    ext w; simp only [mem_preimage, mem_image, mem_empty_iff_false, iff_false, not_exists,
      not_and]
    intro v hv h
    obtain ⟨y, rfl, -⟩ := (j₁_eq_j₂ W₁ W₂).1 h
    exact hVO hv ⟨y, rfl⟩

theorem isOpen_j₂_image {V : Set W₂.W} (hV : IsOpen V) (hVO : V ⊆ O₂ W₂) :
    IsOpen (j₂ W₁ W₂ '' V) := by
  rw [← (isQuotientMap_q W₁ W₂).isOpen_preimage, isOpen_sum_iff]
  constructor
  · convert isOpen_empty using 1
    ext w; simp only [mem_preimage, mem_image, mem_empty_iff_false, iff_false, not_exists,
      not_and]
    intro v hv h
    obtain ⟨y, -, rfl⟩ := (j₁_eq_j₂ W₁ W₂).1 h.symm
    exact hVO hv ⟨y, rfl⟩
  · convert hV using 1
    ext w; exact (j₂_injective W₁ W₂).mem_set_image

/-- the chart domain `j₁` on `W₁` minus the end -/
def F₁ (x₀ : W₁.W) : OpenPartialHomeomorph W₁.W (Glue W₁ W₂) :=
  haveI : Nonempty W₁.W := ⟨x₀⟩
  OpenPartialHomeomorph.ofContinuousOpenRestrict
    ((j₁_injective W₁ W₂).injOn.toPartialEquiv _ (O₁ W₁)) (continuous_j₁ W₁ W₂).continuousOn
    (fun V hV => by
      have := isOpen_j₁_image W₁ W₂ ((isOpen_O₁ W₁).isOpenMap_subtype_val V hV)
        (by rintro _ ⟨v, -, rfl⟩; exact v.2)
      convert this using 1
      ext p
      constructor
      · rintro ⟨v, hv, rfl⟩; exact ⟨v.1, ⟨v, hv, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩; exact ⟨v, hv, rfl⟩) (isOpen_O₁ W₁)

/-- the chart domain `j₂` on `W₂` minus the end -/
def F₂ (x₀ : W₂.W) : OpenPartialHomeomorph W₂.W (Glue W₁ W₂) :=
  haveI : Nonempty W₂.W := ⟨x₀⟩
  OpenPartialHomeomorph.ofContinuousOpenRestrict
    ((j₂_injective W₁ W₂).injOn.toPartialEquiv _ (O₂ W₂)) (continuous_j₂ W₁ W₂).continuousOn
    (fun V hV => by
      have := isOpen_j₂_image W₁ W₂ ((isOpen_O₂ W₂).isOpenMap_subtype_val V hV)
        (by rintro _ ⟨v, -, rfl⟩; exact v.2)
      convert this using 1
      ext p
      constructor
      · rintro ⟨v, hv, rfl⟩; exact ⟨v.1, ⟨v, hv, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩; exact ⟨v, hv, rfl⟩) (isOpen_O₂ W₂)

theorem F₁_apply (x₀ x : W₁.W) : F₁ W₁ W₂ x₀ x = j₁ W₁ W₂ x := rfl
theorem F₁_source (x₀ : W₁.W) : (F₁ W₁ W₂ x₀).source = O₁ W₁ := rfl
theorem F₁_target (x₀ : W₁.W) : (F₁ W₁ W₂ x₀).target = j₁ W₁ W₂ '' O₁ W₁ := rfl
theorem F₂_apply (x₀ x : W₂.W) : F₂ W₁ W₂ x₀ x = j₂ W₁ W₂ x := rfl
theorem F₂_source (x₀ : W₂.W) : (F₂ W₁ W₂ x₀).source = O₂ W₂ := rfl
theorem F₂_target (x₀ : W₂.W) : (F₂ W₁ W₂ x₀).target = j₂ W₁ W₂ '' O₂ W₂ := rfl

end charts

section analytic

theorem cmd_ehs {f : EuclideanHalfSpace 1 → EuclideanHalfSpace 1} {s : Set (EuclideanHalfSpace 1)}
    (h : ContMDiffOn (𝓡∂ 1) 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)) ∞ (fun x => (f x).1) s) :
    ContMDiffOn (𝓡∂ 1) (𝓡∂ 1) ∞ f s := by
  rw [contMDiffOn_iff_target]
  refine ⟨Topology.IsInducing.subtypeVal.continuousOn_iff.2 h.continuousOn, fun y => ?_⟩
  simp only [mfld_simps]
  exact h.mono inter_subset_left

theorem cmd_coord : ContMDiff (𝓡∂ 1) 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)) ∞
    (fun x : EuclideanHalfSpace 1 => x.1) :=
  (𝓡∂ 1).contMDiff

theorem cmd_of_contDiffOn {φ : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)}
    {s : Set (EuclideanHalfSpace 1)} {t : Set (EuclideanSpace ℝ (Fin 1))}
    (hφ : ContDiffOn ℝ ∞ φ t) (hst : ∀ x ∈ s, x.1 ∈ t) :
    ContMDiffOn (𝓡∂ 1) 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)) ∞ (fun x : EuclideanHalfSpace 1 => φ x.1)
      s :=
  hφ.contMDiffOn.comp cmd_coord.contMDiffOn hst

theorem contDiff_single_comp {ψ : ℝ → ℝ} {t : Set ℝ} (hψ : ContDiffOn ℝ ∞ ψ t) :
    ContDiffOn ℝ ∞
      (fun v : EuclideanSpace ℝ (Fin 1) => EuclideanSpace.single (0 : Fin 1) (ψ (v 0)))
      {v | v 0 ∈ t} := by
  have hc : ContDiff ℝ ∞ fun v : EuclideanSpace ℝ (Fin 1) => v 0 :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 1) 0).contDiff
  have hs : ContDiff ℝ ∞ fun r : ℝ => EuclideanSpace.single (0 : Fin 1) r := by
    have : (fun r : ℝ => EuclideanSpace.single (0 : Fin 1) r) =
        fun r => r • EuclideanSpace.single (0 : Fin 1) (1 : ℝ) := by
      funext r; ext i; fin_cases i; simp
    rw [this]; exact contDiff_id.smul contDiff_const
  exact hs.comp_contDiffOn
    (hψ.comp (s := {v : EuclideanSpace ℝ (Fin 1) | v 0 ∈ t}) hc.contDiffOn fun v hv => hv)

end analytic

section gen

theorem mem_groupoid (e : OpenPartialHomeomorph (ℍ n) (ℍ n))
    (h : ContMDiffOn (𝓑 n) (𝓑 n) ∞ e e.source) (h' : ContMDiffOn (𝓑 n) (𝓑 n) ∞ e.symm e.target) :
    e ∈ contDiffGroupoid ∞ (𝓑 n) := by
  simp only [contDiffGroupoid, mem_groupoid_of_pregroupoid, contDiffPregroupoid,
    ← contMDiffOn_iff_contDiffOn]
  refine ⟨?_, ?_⟩
  · exact (𝓑 n).contMDiff.comp_contMDiffOn
      (h.comp ((𝓑 n).contMDiffOn_symm.mono (by simp)) (by grind))
  · exact (𝓑 n).contMDiff.comp_contMDiffOn
      (h'.comp ((𝓑 n).contMDiffOn_symm.mono (by simp)) (by grind))

variable {X : Type*} [TopologicalSpace X] {M M' : Type*} [TopologicalSpace M]
  [ChartedSpace (ℍ n) M] [IsManifold (𝓑 n) ∞ M] [TopologicalSpace M'] [ChartedSpace (ℍ n) M']
  [IsManifold (𝓑 n) ∞ M']

theorem compat_side (F : OpenPartialHomeomorph M X) (F' : OpenPartialHomeomorph M' X)
    (hFF : ContMDiffOn (𝓑 n) (𝓑 n) ∞ (F ≫ₕ F'.symm) (F ≫ₕ F'.symm).source) (x : M) (x' : M') :
    ContMDiffOn (𝓑 n) (𝓑 n) ∞ ((F.symm ≫ₕ chartAt (ℍ n) x).symm ≫ₕ (F'.symm ≫ₕ chartAt (ℍ n) x'))
      ((F.symm ≫ₕ chartAt (ℍ n) x).symm ≫ₕ (F'.symm ≫ₕ chartAt (ℍ n) x')).source := by
  have e : ⇑((F.symm ≫ₕ chartAt (ℍ n) x).symm ≫ₕ (F'.symm ≫ₕ chartAt (ℍ n) x')) =
      chartAt (ℍ n) x' ∘ (F ≫ₕ F'.symm) ∘ (chartAt (ℍ n) x).symm := rfl
  rw [e]
  refine (contMDiffOn_chart (x := x')).comp (hFF.comp (contMDiffOn_chart_symm.mono ?_) ?_) ?_
  · intro z hz; simp only [mfld_simps] at hz ⊢; tauto
  · intro z hz; simp only [mfld_simps] at hz ⊢; tauto
  · intro z hz; simp only [mfld_simps] at hz ⊢; tauto

theorem compat (F : OpenPartialHomeomorph M X) (F' : OpenPartialHomeomorph M' X)
    (hFF : ContMDiffOn (𝓑 n) (𝓑 n) ∞ (F ≫ₕ F'.symm) (F ≫ₕ F'.symm).source)
    (hF'F : ContMDiffOn (𝓑 n) (𝓑 n) ∞ (F' ≫ₕ F.symm) (F' ≫ₕ F.symm).source) (x : M) (x' : M') :
    (F.symm ≫ₕ chartAt (ℍ n) x).symm ≫ₕ (F'.symm ≫ₕ chartAt (ℍ n) x') ∈
      contDiffGroupoid ∞ (𝓑 n) := by
  refine mem_groupoid _ (compat_side F F' hFF x x') ?_
  have := compat_side F' F hF'F x' x
  rw [← OpenPartialHomeomorph.symm_source]
  simpa only [OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm,
    OpenPartialHomeomorph.symm_symm, OpenPartialHomeomorph.trans_assoc] using this

end gen

section collar

variable {W₁ W₂}
variable (c₁ : PartialDiffeomorph (𝓑 n) (𝓑 n) (Y₁ × EuclideanHalfSpace 1) W₁.W ∞)
  (c₂ : PartialDiffeomorph (𝓑 n) (𝓑 n) (Y₁ × EuclideanHalfSpace 1) W₂.W ∞)

/-- the two-sided collar of the seam -/
def b (p : Y₁ × ℝ) : Glue W₁ W₂ :=
  if p.2 ≤ 0 then j₁ W₁ W₂ (c₁ (p.1, hp p.2)) else j₂ W₁ W₂ (c₂ (p.1, hp p.2))

variable {c₁ c₂} (h₁ : IsCollar n W₁.inclOut c₁) (h₂ : IsCollar n W₂.inclIn c₂)
include h₁ h₂

theorem continuous_c₁ : Continuous c₁ :=
  continuousOn_univ.1 (h₁.1 ▸ c₁.toOpenPartialHomeomorph.continuousOn)

theorem continuous_c₂ : Continuous c₂ :=
  continuousOn_univ.1 (h₂.1 ▸ c₂.toOpenPartialHomeomorph.continuousOn)

theorem c₁_inj {p p'} (h : c₁ p = c₁ p') : p = p' :=
  c₁.injOn (h₁.1 ▸ mem_univ p) (h₁.1 ▸ mem_univ p') h

theorem c₂_inj {p p'} (h : c₂ p = c₂ p') : p = p' :=
  c₂.injOn (h₂.1 ▸ mem_univ p) (h₂.1 ▸ mem_univ p') h

theorem continuous_b : Continuous (b c₁ c₂) := by
  refine Continuous.if_le ((continuous_j₁ W₁ W₂).comp ((continuous_c₁ h₁ h₂).comp
    (continuous_fst.prodMk (continuous_hp.comp continuous_snd))))
    ((continuous_j₂ W₁ W₂).comp ((continuous_c₂ h₁ h₂).comp
    (continuous_fst.prodMk (continuous_hp.comp continuous_snd)))) continuous_snd
    continuous_const fun p hp0 => ?_
  simp only [hp0, hp_zero]
  rw [h₁.2, h₂.2]
  exact congrFun (seam W₁ W₂) p.1

theorem b_of_nonpos {y : Y₁} {t : ℝ} (ht : t ≤ 0) :
    b c₁ c₂ (y, t) = j₁ W₁ W₂ (c₁ (y, hp t)) := if_pos ht

theorem b_of_pos {y : Y₁} {t : ℝ} (ht : 0 < t) :
    b c₁ c₂ (y, t) = j₂ W₁ W₂ (c₂ (y, hp t)) := if_neg (not_le.2 ht)

theorem b_of_nonneg {y : Y₁} {t : ℝ} (ht : 0 ≤ t) :
    b c₁ c₂ (y, t) = j₂ W₁ W₂ (c₂ (y, hp t)) := by
  rcases ht.lt_or_eq with ht | rfl
  · exact b_of_pos h₁ h₂ ht
  · rw [b_of_nonpos h₁ h₂ le_rfl, hp_zero, h₁.2, h₂.2]
    exact congrFun (seam W₁ W₂) y

theorem j₁_mem_image_b {w : W₁.W} {U : Set (Y₁ × ℝ)} :
    j₁ W₁ W₂ w ∈ b c₁ c₂ '' U ↔ w ∈ c₁ '' {p | (p.1, -(p.2.1 0)) ∈ U} := by
  constructor
  · rintro ⟨⟨y, t⟩, hU, h⟩
    rcases le_or_gt t 0 with ht | ht
    · rw [b_of_nonpos h₁ h₂ ht] at h
      refine ⟨(y, hp t), ?_, j₁_injective W₁ W₂ h⟩
      simpa [hp_coord, abs_of_nonpos ht] using hU
    · rw [b_of_pos h₁ h₂ ht] at h
      obtain ⟨y', rfl, h'⟩ := (j₁_eq_j₂ W₁ W₂).1 h.symm
      rw [← h₂.2] at h'
      have := congrArg Prod.snd (c₂_inj h₁ h₂ h')
      exact absurd (hp_eq_zero this) ht.ne'
  · rintro ⟨⟨y, s⟩, hU, rfl⟩
    refine ⟨_, hU, ?_⟩
    rw [b_of_nonpos h₁ h₂ (neg_nonpos.2 s.2), hp_neg_coord]

theorem j₂_mem_image_b {w : W₂.W} {U : Set (Y₁ × ℝ)} :
    j₂ W₁ W₂ w ∈ b c₁ c₂ '' U ↔ w ∈ c₂ '' {p | (p.1, p.2.1 0) ∈ U} := by
  constructor
  · rintro ⟨⟨y, t⟩, hU, h⟩
    rcases le_or_gt 0 t with ht | ht
    · rw [b_of_nonneg h₁ h₂ ht] at h
      refine ⟨(y, hp t), ?_, j₂_injective W₁ W₂ h⟩
      simpa [hp_coord, abs_of_nonneg ht] using hU
    · rw [b_of_nonpos h₁ h₂ ht.le] at h
      obtain ⟨y', h', rfl⟩ := (j₁_eq_j₂ W₁ W₂).1 h
      rw [← h₁.2] at h'
      have := congrArg Prod.snd (c₁_inj h₁ h₂ h')
      exact absurd (hp_eq_zero this) ht.ne
  · rintro ⟨⟨y, s⟩, hU, rfl⟩
    refine ⟨_, hU, ?_⟩
    have := hp_neg_coord s
    rw [b_of_nonneg h₁ h₂ s.2]
    congr 3
    apply Subtype.ext; ext i; fin_cases i; simp [hp, abs_of_nonneg s.2]

theorem isOpenMap_b : IsOpenMap (b c₁ c₂) := by
  intro U hU
  rw [← (isQuotientMap_q W₁ W₂).isOpen_preimage, isOpen_sum_iff]
  constructor
  · have : Sum.inl ⁻¹' (q W₁ W₂ ⁻¹' (b c₁ c₂ '' U)) = c₁ '' {p | (p.1, -(p.2.1 0)) ∈ U} :=
      Set.ext fun w => j₁_mem_image_b h₁ h₂
    rw [this]
    refine c₁.toOpenPartialHomeomorph.isOpen_image_of_subset_source ?_ (h₁.1 ▸ subset_univ _)
    exact hU.preimage (continuous_fst.prodMk (((continuous_apply 0).comp
      ((PiLp.continuous_ofLp 2 _).comp (continuous_subtype_val.comp continuous_snd))).neg))
  · have : Sum.inr ⁻¹' (q W₁ W₂ ⁻¹' (b c₁ c₂ '' U)) = c₂ '' {p | (p.1, p.2.1 0) ∈ U} :=
      Set.ext fun w => j₂_mem_image_b h₁ h₂
    rw [this]
    refine c₂.toOpenPartialHomeomorph.isOpen_image_of_subset_source ?_ (h₂.1 ▸ subset_univ _)
    exact hU.preimage (continuous_fst.prodMk ((continuous_apply 0).comp
      ((PiLp.continuous_ofLp 2 _).comp (continuous_subtype_val.comp continuous_snd))))

theorem b_injective : Function.Injective (b c₁ c₂) := by
  rintro ⟨y, t⟩ ⟨y', t'⟩ h
  have key : ∀ {y y' : Y₁} {t t' : ℝ}, t ≤ 0 → b c₁ c₂ (y, t) = b c₁ c₂ (y', t') →
      (y, t) = (y', t') := by
    intro y y' t t' ht h
    have h1 : j₁ W₁ W₂ (c₁ (y, hp t)) ∈ b c₁ c₂ '' {(y', t')} := ⟨_, rfl, by
      rw [← h, b_of_nonpos h₁ h₂ ht]⟩
    obtain ⟨p, hp', hpe⟩ := (j₁_mem_image_b h₁ h₂).1 h1
    cases c₁_inj h₁ h₂ hpe
    simp only [mem_ofPred_eq, mem_singleton_iff, Prod.mk.injEq, hp_coord,
      abs_of_nonpos ht, neg_neg] at hp'
    rw [hp'.1, hp'.2]
  rcases le_or_gt t 0 with ht | ht
  · exact key ht h
  rcases le_or_gt t' 0 with ht' | ht'
  · exact (key ht' h.symm).symm
  rw [b_of_pos h₁ h₂ ht, b_of_pos h₁ h₂ ht'] at h
  have := c₂_inj h₁ h₂ (j₂_injective W₁ W₂ h)
  simp only [Prod.mk.injEq] at this
  have e := congrArg (fun s : EuclideanHalfSpace 1 => s.1 0) this.2
  simp only [hp_coord, abs_of_pos ht, abs_of_pos ht'] at e
  rw [this.1, e]

theorem isOpenEmbedding_b : IsOpenEmbedding (b c₁ c₂) :=
  .of_continuous_injective_isOpenMap (continuous_b h₁ h₂) (b_injective h₁ h₂) (isOpenMap_b h₁ h₂)

/-- the point of the open half-line with coordinate `exp t` -/
def expH (t : ℝ) : EuclideanHalfSpace 1 := ⟨EuclideanSpace.single 0 (Real.exp t), by
  simp only [PiLp.single_apply, if_true]; exact (Real.exp_pos t).le⟩

omit h₁ h₂ in
theorem expH_coord (t : ℝ) : (expH t).1 0 = Real.exp t := by simp [expH]

omit h₁ h₂ in
theorem expH_log (s : EuclideanHalfSpace 1) (hs : 0 < s.1 0) : expH (Real.log (s.1 0)) = s := by
  apply Subtype.ext; ext i; fin_cases i; simp [expH, Real.exp_log hs]

omit h₁ h₂ in
theorem continuous_expH : Continuous expH := by
  refine Continuous.subtype_mk ?_ _
  exact (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => by
    by_cases h : i = 0 <;> simp [h] <;> first | exact Real.continuous_exp | exact continuous_const)

omit h₁ h₂ in
theorem continuous_coord : Continuous fun s : EuclideanHalfSpace 1 => s.1 0 :=
  (continuous_apply 0).comp ((PiLp.continuous_ofLp 2 _).comp continuous_subtype_val)

/-- the open half of `Y₁ × [0, ∞)` -/
def S₃ : Set (Y₁ × EuclideanHalfSpace 1) := {p | 0 < p.2.1 0}

omit h₁ h₂ in
theorem isOpen_S₃ : IsOpen (S₃ (Y₁ := Y₁)) :=
  isOpen_lt continuous_const (continuous_coord.comp continuous_snd)

/-- the seam coordinate map -/
def g₃ (p : Y₁ × EuclideanHalfSpace 1) : Glue W₁ W₂ := b c₁ c₂ (p.1, Real.log (p.2.1 0))

theorem g₃_injOn : InjOn (g₃ (c₁ := c₁) (c₂ := c₂)) S₃ := by
  rintro ⟨y, s⟩ hs ⟨y', s'⟩ hs' h
  have := b_injective h₁ h₂ h
  simp only [Prod.mk.injEq] at this
  rw [← expH_log s hs, ← expH_log s' hs', this.1, this.2]

theorem image_g₃ {V : Set (Y₁ × EuclideanHalfSpace 1)} (hV : V ⊆ S₃) :
    g₃ (c₁ := c₁) (c₂ := c₂) '' V = b c₁ c₂ '' {p | (p.1, expH p.2) ∈ V} := by
  ext z; constructor
  · rintro ⟨⟨y, s⟩, hs, rfl⟩
    refine ⟨(y, Real.log (s.1 0)), ?_, rfl⟩
    simpa [expH_log s (hV hs)] using hs
  · rintro ⟨⟨y, t⟩, ht, rfl⟩
    refine ⟨_, ht, ?_⟩
    simp [g₃, expH_coord]

/-- the chart domain on the bicollar of the seam -/
def F₃ (p₀ : Y₁ × EuclideanHalfSpace 1) :
    OpenPartialHomeomorph (Y₁ × EuclideanHalfSpace 1) (Glue W₁ W₂) :=
  haveI : Nonempty (Y₁ × EuclideanHalfSpace 1) := ⟨p₀⟩
  OpenPartialHomeomorph.ofContinuousOpenRestrict
    ((g₃_injOn h₁ h₂).toPartialEquiv _ S₃)
    ((continuous_b h₁ h₂).comp_continuousOn (continuous_fst.continuousOn.prodMk
      (Real.continuousOn_log.comp (continuous_coord.comp continuous_snd).continuousOn
        fun p hp => (ne_of_gt hp : p.2.1 0 ≠ 0))))
    (fun V hV => by
      have hV' := isOpen_S₃.isOpenMap_subtype_val V hV
      have := (isOpenMap_b h₁ h₂) _ (hV'.preimage (continuous_fst.prodMk
        (continuous_expH.comp continuous_snd)))
      change IsOpen (b c₁ c₂ '' {p | (p.1, expH p.2) ∈ Subtype.val '' V}) at this
      rw [← image_g₃ h₁ h₂ (by rintro _ ⟨v, -, rfl⟩; exact v.2)] at this
      convert this using 1
      ext p
      constructor
      · rintro ⟨v, hv, rfl⟩; exact ⟨v.1, ⟨v, hv, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩; exact ⟨v, hv, rfl⟩) isOpen_S₃

theorem F₃_apply (p₀ p) : F₃ h₁ h₂ p₀ p = g₃ (c₁ := c₁) (c₂ := c₂) p := rfl
theorem F₃_source (p₀) : (F₃ h₁ h₂ p₀).source = S₃ := rfl
theorem F₃_target (p₀) : (F₃ h₁ h₂ p₀).target = g₃ (c₁ := c₁) (c₂ := c₂) '' S₃ := rfl

theorem range_b_subset : range (b c₁ c₂) ⊆ g₃ (c₁ := c₁) (c₂ := c₂) '' S₃ := by
  rintro _ ⟨⟨y, t⟩, rfl⟩
  refine ⟨(y, expH t), ?_, ?_⟩
  · show 0 < (expH t).1 0; rw [expH_coord]; exact Real.exp_pos t
  · simp [g₃, expH_coord]

theorem cover (p : Glue W₁ W₂) :
    p ∈ j₁ W₁ W₂ '' O₁ W₁ ∨ p ∈ j₂ W₁ W₂ '' O₂ W₂ ∨ p ∈ g₃ (c₁ := c₁) (c₂ := c₂) '' S₃ := by
  obtain ⟨a | a, rfl⟩ := surjective_q W₁ W₂ p
  · by_cases ha : a ∈ O₁ W₁
    · exact Or.inl ⟨a, ha, rfl⟩
    · obtain ⟨y, rfl⟩ := not_not.1 ha
      refine Or.inr (Or.inr (range_b_subset h₁ h₂ ⟨(y, 0), ?_⟩))
      rw [b_of_nonpos h₁ h₂ le_rfl, hp_zero, h₁.2]; rfl
  · by_cases ha : a ∈ O₂ W₂
    · exact Or.inr (Or.inl ⟨a, ha, rfl⟩)
    · obtain ⟨y, rfl⟩ := not_not.1 ha
      refine Or.inr (Or.inr (range_b_subset h₁ h₂ ⟨(y, 0), ?_⟩))
      rw [b_of_nonneg h₁ h₂ le_rfl, hp_zero, h₂.2]; rfl

theorem cover₂ {p : Glue W₁ W₂} (h₃ : p ∉ g₃ (c₁ := c₁) (c₂ := c₂) '' S₃)
    (h₁' : p ∉ j₁ W₁ W₂ '' O₁ W₁) : p ∈ j₂ W₁ W₂ '' O₂ W₂ :=
  ((cover h₁ h₂ p).resolve_left h₁').resolve_right h₃

open Classical in
/-- the chart at a point of the glued space -/
def chartG (p : Glue W₁ W₂) : OpenPartialHomeomorph (Glue W₁ W₂) (ℍ n) :=
  if h₃ : p ∈ g₃ (c₁ := c₁) (c₂ := c₂) '' S₃ then
    (F₃ h₁ h₂ h₃.choose).symm ≫ₕ chartAt (ℍ n) h₃.choose
  else if h₁' : p ∈ j₁ W₁ W₂ '' O₁ W₁ then
    (F₁ W₁ W₂ h₁'.choose).symm ≫ₕ chartAt (ℍ n) h₁'.choose
  else
    (F₂ W₁ W₂ (cover₂ h₁ h₂ h₃ h₁').choose).symm ≫ₕ chartAt (ℍ n) (cover₂ h₁ h₂ h₃ h₁').choose

omit h₁ h₂ in
theorem mem_src {M X : Type*} [TopologicalSpace M] [ChartedSpace (ℍ n) M] [TopologicalSpace X]
    (F : OpenPartialHomeomorph M X) {x : M} {p : X} (hx : x ∈ F.source) (he : F x = p) :
    p ∈ (F.symm ≫ₕ chartAt (ℍ n) x).source := by
  subst he
  simp only [mfld_simps, F.map_source hx, F.left_inv hx, mem_chart_source, and_self]

theorem mem_chartG_source (p : Glue W₁ W₂) : p ∈ (chartG h₁ h₂ p).source := by
  unfold chartG
  split_ifs with h₃ h₁'
  · exact mem_src (F₃ h₁ h₂ h₃.choose) h₃.choose_spec.1 h₃.choose_spec.2
  · exact mem_src (F₁ W₁ W₂ h₁'.choose) h₁'.choose_spec.1 h₁'.choose_spec.2
  · have h₂' := cover₂ h₁ h₂ h₃ h₁'
    exact mem_src (F₂ W₁ W₂ h₂'.choose) h₂'.choose_spec.1 h₂'.choose_spec.2

/-- the charted space structure of the glued space -/
@[instance_reducible]
def chartedSpace : ChartedSpace (ℍ n) (Glue W₁ W₂) where
  atlas := range (chartG h₁ h₂)
  chartAt := chartG h₁ h₂
  mem_chart_source := mem_chartG_source h₁ h₂
  chart_mem_atlas p := ⟨p, rfl⟩

omit h₁ h₂ in
theorem cmd_eN : ContMDiff (𝓡∂ 1) (𝓡∂ 1) ∞ fun s : EuclideanHalfSpace 1 => expH (-(s.1 0)) := by
  rw [← contMDiffOn_univ]
  refine cmd_ehs ?_
  refine cmd_of_contDiffOn
    (φ := fun v => EuclideanSpace.single (0 : Fin 1) (Real.exp (-(v 0))))
    (t := {v | v 0 ∈ univ}) ?_ fun _ _ => trivial
  exact contDiff_single_comp (ψ := fun r => Real.exp (-r)) (t := univ)
    (Real.contDiff_exp.comp contDiff_neg).contDiffOn

omit h₁ h₂ in
theorem cmd_lA : ContMDiffOn (𝓡∂ 1) (𝓡∂ 1) ∞ (fun s : EuclideanHalfSpace 1 => hp (Real.log (s.1 0)))
    {s | 0 < s.1 0 ∧ s.1 0 ≠ 1} := by
  refine cmd_ehs ?_
  refine cmd_of_contDiffOn
    (φ := fun v => EuclideanSpace.single (0 : Fin 1) (|Real.log (v 0)|))
    (t := {v | v 0 ∈ {r : ℝ | 0 < r ∧ r ≠ 1}}) ?_ fun _ h => h
  refine contDiff_single_comp (ψ := fun r => |Real.log r|) fun r hr => ?_
  have h0 : r ≠ 0 := hr.1.ne'
  have hl : Real.log r ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one hr.1 hr.2
  exact ((contDiffAt_abs hl).comp r (Real.contDiffAt_log.2 h0)).contDiffWithinAt

theorem source_sub_target₁ {a a'} {x : W₁.W}
    (hx : x ∈ (F₁ W₁ W₂ a ≫ₕ (F₃ h₁ h₂ a').symm).source) : x ∈ c₁.target := by
  obtain ⟨-, p, -, hp'⟩ := hx
  have : j₁ W₁ W₂ x ∈ b c₁ c₂ '' univ := ⟨_, trivial, hp'.trans rfl⟩
  obtain ⟨z, -, rfl⟩ := (j₁_mem_image_b h₁ h₂).1 this
  exact c₁.map_source (h₁.1 ▸ mem_univ z)

theorem t13 (a a') : ContMDiffOn (𝓑 n) (𝓑 n) ∞ (F₁ W₁ W₂ a ≫ₕ (F₃ h₁ h₂ a').symm)
    (F₁ W₁ W₂ a ≫ₕ (F₃ h₁ h₂ a').symm).source := by
  have hsm : ContMDiffOn (𝓑 n) (𝓑 n) ∞
      (Prod.map id (fun s : EuclideanHalfSpace 1 => expH (-(s.1 0))) ∘ c₁.symm) c₁.target :=
    (contMDiff_id.prodMap cmd_eN).comp_contMDiffOn c₁.contMDiffOn_invFun
  refine (hsm.mono fun x hx => source_sub_target₁ h₁ h₂ hx).congr fun x hx => ?_
  have hxt := source_sub_target₁ h₁ h₂ hx
  have hin : (Prod.map id (fun s : EuclideanHalfSpace 1 => expH (-(s.1 0))) (c₁.symm x)) ∈
      (F₃ h₁ h₂ a').source := by
    show 0 < (expH _).1 0; rw [expH_coord]; exact Real.exp_pos _
  show (F₃ h₁ h₂ a').symm (F₁ W₁ W₂ a x) = _
  rw [eq_comm, Function.comp_apply]
  refine ((F₃ h₁ h₂ a').eq_symm_apply hin hx.2).2 ?_
  show g₃ (c₁ := c₁) (c₂ := c₂) _ = j₁ W₁ W₂ x
  simp only [g₃, Prod.map_fst, Prod.map_snd, id, expH_coord, Real.log_exp]
  rw [b_of_nonpos h₁ h₂ (neg_nonpos.2 (c₁.symm x).2.2), hp_neg_coord]
  exact congrArg _ (c₁.toPartialEquiv.right_inv hxt)

theorem lt_one_of_mem₃₁ {a a'} {p : Y₁ × EuclideanHalfSpace 1}
    (hp : p ∈ (F₃ h₁ h₂ a ≫ₕ (F₁ W₁ W₂ a').symm).source) : p.2.1 0 < 1 := by
  obtain ⟨hS, x, hxO, hx⟩ := hp
  by_contra hlt
  have hl : 0 ≤ Real.log (p.2.1 0) := Real.log_nonneg (not_lt.1 hlt)
  have e : j₁ W₁ W₂ x = j₂ W₁ W₂ (c₂ (p.1, hp (Real.log (p.2.1 0)))) := by
    rw [← b_of_nonneg h₁ h₂ hl]; exact hx
  obtain ⟨y, rfl, -⟩ := (j₁_eq_j₂ W₁ W₂).1 e
  exact hxO ⟨y, rfl⟩

theorem t31 (a a') : ContMDiffOn (𝓑 n) (𝓑 n) ∞ (F₃ h₁ h₂ a ≫ₕ (F₁ W₁ W₂ a').symm)
    (F₃ h₁ h₂ a ≫ₕ (F₁ W₁ W₂ a').symm).source := by
  have hsm : ContMDiffOn (𝓑 n) (𝓑 n) ∞
      (c₁ ∘ Prod.map id (fun s : EuclideanHalfSpace 1 => hp (Real.log (s.1 0))))
      (univ ×ˢ {s | 0 < s.1 0 ∧ s.1 0 ≠ 1}) :=
    c₁.contMDiffOn.comp (contMDiffOn_id.prodMap cmd_lA) fun _ _ => h₁.1 ▸ mem_univ _
  refine (hsm.mono fun p hp => ⟨trivial, hp.1, (lt_one_of_mem₃₁ h₁ h₂ hp).ne⟩).congr
    fun p hp' => ?_
  have h1 := lt_one_of_mem₃₁ h₁ h₂ hp'
  have hl : Real.log (p.2.1 0) ≤ 0 := Real.log_nonpos (le_of_lt hp'.1) h1.le
  obtain ⟨hS, x, hxO, hx⟩ := hp'
  have e : j₁ W₁ W₂ (c₁ (p.1, hp (Real.log (p.2.1 0)))) = g₃ (c₁ := c₁) (c₂ := c₂) p := by
    rw [← b_of_nonpos h₁ h₂ hl]; rfl
  have hin : c₁ (p.1, hp (Real.log (p.2.1 0))) ∈ (F₁ W₁ W₂ a').source := by
    have : c₁ (p.1, hp (Real.log (p.2.1 0))) = x :=
      j₁_injective W₁ W₂ (e.trans hx.symm)
    rw [this]; exact hxO
  show (F₁ W₁ W₂ a').symm (g₃ (c₁ := c₁) (c₂ := c₂) p) = _
  rw [eq_comm]
  exact ((F₁ W₁ W₂ a').eq_symm_apply hin ⟨x, hxO, hx⟩).2 e

omit h₁ h₂ in
theorem hp_coord_self (s : EuclideanHalfSpace 1) : hp (s.1 0) = s := by
  apply Subtype.ext; ext i; fin_cases i; simp [hp, abs_of_nonneg s.2]

omit h₁ h₂ in
theorem cmd_eP : ContMDiff (𝓡∂ 1) (𝓡∂ 1) ∞ fun s : EuclideanHalfSpace 1 => expH (s.1 0) := by
  rw [← contMDiffOn_univ]
  refine cmd_ehs ?_
  refine cmd_of_contDiffOn
    (φ := fun v => EuclideanSpace.single (0 : Fin 1) (Real.exp (v 0)))
    (t := {v | v 0 ∈ univ}) ?_ fun _ _ => trivial
  exact contDiff_single_comp (ψ := fun r => Real.exp r) (t := univ) Real.contDiff_exp.contDiffOn

theorem source_sub_target₂ {a a'} {x : W₂.W}
    (hx : x ∈ (F₂ W₁ W₂ a ≫ₕ (F₃ h₁ h₂ a').symm).source) : x ∈ c₂.target := by
  obtain ⟨-, p, -, hp'⟩ := hx
  have : j₂ W₁ W₂ x ∈ b c₁ c₂ '' univ := ⟨_, trivial, hp'.trans rfl⟩
  obtain ⟨z, -, rfl⟩ := (j₂_mem_image_b h₁ h₂).1 this
  exact c₂.map_source (h₂.1 ▸ mem_univ z)

theorem t23 (a a') : ContMDiffOn (𝓑 n) (𝓑 n) ∞ (F₂ W₁ W₂ a ≫ₕ (F₃ h₁ h₂ a').symm)
    (F₂ W₁ W₂ a ≫ₕ (F₃ h₁ h₂ a').symm).source := by
  have hsm : ContMDiffOn (𝓑 n) (𝓑 n) ∞
      (Prod.map id (fun s : EuclideanHalfSpace 1 => expH (s.1 0)) ∘ c₂.symm) c₂.target :=
    (contMDiff_id.prodMap cmd_eP).comp_contMDiffOn c₂.contMDiffOn_invFun
  refine (hsm.mono fun x hx => source_sub_target₂ h₁ h₂ hx).congr fun x hx => ?_
  have hxt := source_sub_target₂ h₁ h₂ hx
  have hin : (Prod.map id (fun s : EuclideanHalfSpace 1 => expH (s.1 0)) (c₂.symm x)) ∈
      (F₃ h₁ h₂ a').source := by
    show 0 < (expH _).1 0; rw [expH_coord]; exact Real.exp_pos _
  show (F₃ h₁ h₂ a').symm (F₂ W₁ W₂ a x) = _
  rw [eq_comm, Function.comp_apply]
  refine ((F₃ h₁ h₂ a').eq_symm_apply hin hx.2).2 ?_
  show g₃ (c₁ := c₁) (c₂ := c₂) _ = j₂ W₁ W₂ x
  simp only [g₃, Prod.map_fst, Prod.map_snd, id, expH_coord, Real.log_exp]
  rw [b_of_nonneg h₁ h₂ (c₂.symm x).2.2, hp_coord_self]
  exact congrArg _ (c₂.toPartialEquiv.right_inv hxt)

theorem one_lt_of_mem₃₂ {a a'} {p : Y₁ × EuclideanHalfSpace 1}
    (hp : p ∈ (F₃ h₁ h₂ a ≫ₕ (F₂ W₁ W₂ a').symm).source) : 1 < p.2.1 0 := by
  obtain ⟨hS, x, hxO, hx⟩ := hp
  by_contra hlt
  have hl : Real.log (p.2.1 0) ≤ 0 := Real.log_nonpos (le_of_lt hS) (not_lt.1 hlt)
  have e : j₁ W₁ W₂ (c₁ (p.1, hp (Real.log (p.2.1 0)))) = j₂ W₁ W₂ x := by
    rw [← b_of_nonpos h₁ h₂ hl]; exact hx.symm
  obtain ⟨y, -, rfl⟩ := (j₁_eq_j₂ W₁ W₂).1 e
  exact hxO ⟨y, rfl⟩

theorem t32 (a a') : ContMDiffOn (𝓑 n) (𝓑 n) ∞ (F₃ h₁ h₂ a ≫ₕ (F₂ W₁ W₂ a').symm)
    (F₃ h₁ h₂ a ≫ₕ (F₂ W₁ W₂ a').symm).source := by
  have hsm : ContMDiffOn (𝓑 n) (𝓑 n) ∞
      (c₂ ∘ Prod.map id (fun s : EuclideanHalfSpace 1 => hp (Real.log (s.1 0))))
      (univ ×ˢ {s | 0 < s.1 0 ∧ s.1 0 ≠ 1}) :=
    c₂.contMDiffOn.comp (contMDiffOn_id.prodMap cmd_lA) fun _ _ => h₂.1 ▸ mem_univ _
  refine (hsm.mono fun p hp => ⟨trivial, hp.1, (one_lt_of_mem₃₂ h₁ h₂ hp).ne'⟩).congr
    fun p hp' => ?_
  have h1 := one_lt_of_mem₃₂ h₁ h₂ hp'
  have hl : 0 ≤ Real.log (p.2.1 0) := Real.log_nonneg h1.le
  obtain ⟨hS, x, hxO, hx⟩ := hp'
  have e : j₂ W₁ W₂ (c₂ (p.1, hp (Real.log (p.2.1 0)))) = g₃ (c₁ := c₁) (c₂ := c₂) p := by
    rw [← b_of_nonneg h₁ h₂ hl]; rfl
  have hin : c₂ (p.1, hp (Real.log (p.2.1 0))) ∈ (F₂ W₁ W₂ a').source := by
    have : c₂ (p.1, hp (Real.log (p.2.1 0))) = x :=
      j₂_injective W₁ W₂ (e.trans hx.symm)
    rw [this]; exact hxO
  show (F₂ W₁ W₂ a').symm (g₃ (c₁ := c₁) (c₂ := c₂) p) = _
  rw [eq_comm]
  exact ((F₂ W₁ W₂ a').eq_symm_apply hin ⟨x, hxO, hx⟩).2 e

omit h₁ h₂ in
theorem self_ok {M X : Type*} [TopologicalSpace M] [ChartedSpace (ℍ n) M] [IsManifold (𝓑 n) ∞ M]
    [TopologicalSpace X] (F F' : OpenPartialHomeomorph M X) (hf : ∀ x, F x = F' x)
    (hs : F.source = F'.source) :
    ContMDiffOn (𝓑 n) (𝓑 n) ∞ (F ≫ₕ F'.symm) (F ≫ₕ F'.symm).source := by
  refine contMDiffOn_id.congr fun x hx => ?_
  show F'.symm (F x) = x
  rw [hf]; exact F'.left_inv (hs ▸ hx.1)

omit h₁ h₂ in
theorem empty_ok {M M' X : Type*} [TopologicalSpace M] [ChartedSpace (ℍ n) M]
    [TopologicalSpace M'] [ChartedSpace (ℍ n) M'] [TopologicalSpace X]
    (F : OpenPartialHomeomorph M X) (F' : OpenPartialHomeomorph M' X)
    (h : ∀ x ∈ F.source, F x ∉ F'.target) :
    ContMDiffOn (𝓑 n) (𝓑 n) ∞ (F ≫ₕ F'.symm) (F ≫ₕ F'.symm).source :=
  fun x hx => (h x hx.1 hx.2).elim

omit h₁ h₂ in
theorem disj₁₂ (a a') : ∀ x ∈ (F₁ W₁ W₂ a).source, F₁ W₁ W₂ a x ∉ (F₂ W₁ W₂ a').target := by
  rintro x hx ⟨z, -, hz⟩
  obtain ⟨y, rfl, -⟩ := (j₁_eq_j₂ W₁ W₂).1 hz.symm
  exact hx ⟨y, rfl⟩

omit h₁ h₂ in
theorem disj₂₁ (a a') : ∀ x ∈ (F₂ W₁ W₂ a).source, F₂ W₁ W₂ a x ∉ (F₁ W₁ W₂ a').target := by
  rintro x hx ⟨z, -, hz⟩
  obtain ⟨y, -, rfl⟩ := (j₁_eq_j₂ W₁ W₂).1 hz
  exact hx ⟨y, rfl⟩

theorem chartG_cases (p : Glue W₁ W₂) :
    (∃ a x, chartG h₁ h₂ p = (F₁ W₁ W₂ a).symm ≫ₕ chartAt (ℍ n) x) ∨
    (∃ a x, chartG h₁ h₂ p = (F₂ W₁ W₂ a).symm ≫ₕ chartAt (ℍ n) x) ∨
    (∃ a x, chartG h₁ h₂ p = (F₃ h₁ h₂ a).symm ≫ₕ chartAt (ℍ n) x) := by
  unfold chartG
  split_ifs
  · exact Or.inr (Or.inr ⟨_, _, rfl⟩)
  · exact Or.inl ⟨_, _, rfl⟩
  · exact Or.inr (Or.inl ⟨_, _, rfl⟩)

theorem isManifold : letI := chartedSpace h₁ h₂; IsManifold (𝓑 n) ∞ (Glue W₁ W₂) := by
  let := chartedSpace h₁ h₂
  refine { compatible := ?_ }
  rintro _ _ ⟨p, rfl⟩ ⟨p', rfl⟩
  rcases chartG_cases h₁ h₂ p with ⟨a, x, e⟩ | ⟨a, x, e⟩ | ⟨a, x, e⟩ <;>
  rcases chartG_cases h₁ h₂ p' with ⟨a', x', e'⟩ | ⟨a', x', e'⟩ | ⟨a', x', e'⟩ <;>
  rw [e, e']
  · exact compat _ _ (self_ok _ _ (fun _ => rfl) rfl) (self_ok _ _ (fun _ => rfl) rfl) _ _
  · exact compat _ _ (empty_ok _ _ (disj₁₂ _ _)) (empty_ok _ _ (disj₂₁ _ _)) _ _
  · exact compat _ _ (t13 h₁ h₂ _ _) (t31 h₁ h₂ _ _) _ _
  · exact compat _ _ (empty_ok _ _ (disj₂₁ _ _)) (empty_ok _ _ (disj₁₂ _ _)) _ _
  · exact compat _ _ (self_ok _ _ (fun _ => rfl) rfl) (self_ok _ _ (fun _ => rfl) rfl) _ _
  · exact compat _ _ (t23 h₁ h₂ _ _) (t32 h₁ h₂ _ _) _ _
  · exact compat _ _ (t31 h₁ h₂ _ _) (t13 h₁ h₂ _ _) _ _
  · exact compat _ _ (t32 h₁ h₂ _ _) (t23 h₁ h₂ _ _) _ _
  · exact compat _ _ (self_ok _ _ (fun _ => rfl) rfl) (self_ok _ _ (fun _ => rfl) rfl) _ _

theorem mem_maxAtlas₁ (a : W₁.W) (x : W₁.W) : letI := chartedSpace h₁ h₂;
    (F₁ W₁ W₂ a).symm ≫ₕ chartAt (ℍ n) x ∈
      (contDiffGroupoid ∞ (𝓑 n)).maximalAtlas (Glue W₁ W₂) := by
  let := chartedSpace h₁ h₂
  rintro _ ⟨p, rfl⟩
  rcases chartG_cases h₁ h₂ p with ⟨a', x', e'⟩ | ⟨a', x', e'⟩ | ⟨a', x', e'⟩ <;> rw [e']
  · exact ⟨compat _ _ (self_ok _ _ (fun _ => rfl) rfl) (self_ok _ _ (fun _ => rfl) rfl) _ _,
      compat _ _ (self_ok _ _ (fun _ => rfl) rfl) (self_ok _ _ (fun _ => rfl) rfl) _ _⟩
  · exact ⟨compat _ _ (empty_ok _ _ (disj₁₂ _ _)) (empty_ok _ _ (disj₂₁ _ _)) _ _,
      compat _ _ (empty_ok _ _ (disj₂₁ _ _)) (empty_ok _ _ (disj₁₂ _ _)) _ _⟩
  · exact ⟨compat _ _ (t13 h₁ h₂ _ _) (t31 h₁ h₂ _ _) _ _,
      compat _ _ (t31 h₁ h₂ _ _) (t13 h₁ h₂ _ _) _ _⟩

theorem mem_maxAtlas₂ (a : W₂.W) (x : W₂.W) : letI := chartedSpace h₁ h₂;
    (F₂ W₁ W₂ a).symm ≫ₕ chartAt (ℍ n) x ∈
      (contDiffGroupoid ∞ (𝓑 n)).maximalAtlas (Glue W₁ W₂) := by
  let := chartedSpace h₁ h₂
  rintro _ ⟨p, rfl⟩
  rcases chartG_cases h₁ h₂ p with ⟨a', x', e'⟩ | ⟨a', x', e'⟩ | ⟨a', x', e'⟩ <;> rw [e']
  · exact ⟨compat _ _ (empty_ok _ _ (disj₂₁ _ _)) (empty_ok _ _ (disj₁₂ _ _)) _ _,
      compat _ _ (empty_ok _ _ (disj₁₂ _ _)) (empty_ok _ _ (disj₂₁ _ _)) _ _⟩
  · exact ⟨compat _ _ (self_ok _ _ (fun _ => rfl) rfl) (self_ok _ _ (fun _ => rfl) rfl) _ _,
      compat _ _ (self_ok _ _ (fun _ => rfl) rfl) (self_ok _ _ (fun _ => rfl) rfl) _ _⟩
  · exact ⟨compat _ _ (t23 h₁ h₂ _ _) (t32 h₁ h₂ _ _) _ _,
      compat _ _ (t32 h₁ h₂ _ _) (t23 h₁ h₂ _ _) _ _⟩

theorem mem_maxAtlas₃ (a x : Y₁ × EuclideanHalfSpace 1) : letI := chartedSpace h₁ h₂;
    (F₃ h₁ h₂ a).symm ≫ₕ chartAt (ℍ n) x ∈
      (contDiffGroupoid ∞ (𝓑 n)).maximalAtlas (Glue W₁ W₂) := by
  let := chartedSpace h₁ h₂
  rintro _ ⟨p, rfl⟩
  rcases chartG_cases h₁ h₂ p with ⟨a', x', e'⟩ | ⟨a', x', e'⟩ | ⟨a', x', e'⟩ <;> rw [e']
  · exact ⟨compat _ _ (t31 h₁ h₂ _ _) (t13 h₁ h₂ _ _) _ _,
      compat _ _ (t13 h₁ h₂ _ _) (t31 h₁ h₂ _ _) _ _⟩
  · exact ⟨compat _ _ (t32 h₁ h₂ _ _) (t23 h₁ h₂ _ _) _ _,
      compat _ _ (t23 h₁ h₂ _ _) (t32 h₁ h₂ _ _) _ _⟩
  · exact ⟨compat _ _ (self_ok _ _ (fun _ => rfl) rfl) (self_ok _ _ (fun _ => rfl) rfl) _ _,
      compat _ _ (self_ok _ _ (fun _ => rfl) rfl) (self_ok _ _ (fun _ => rfl) rfl) _ _⟩

end collar

end Gluing

namespace Gluing

section orient_gen

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M N : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] [TopologicalSpace N] [ChartedSpace H N] {m : ℕ}

/-- a basis and its image under a linear equivalence carry orientations `ω` and `map L ω` -/
theorem orient_pres (o : TangentOrientation I M m)
    (w : ∀ y : N, Orientation ℝ (TangentSpace I y) (Fin m)) (f : M → N) (x : M)
    (L : TangentSpace I x ≃ₗ[ℝ] TangentSpace I (f x)) (hL : ∀ v, L v = mfderiv I I f x v)
    (h : w (f x) = Orientation.map (Fin m) L (o.toFun x))
    (b : Module.Basis (Fin m) ℝ (TangentSpace I x))
    (b' : Module.Basis (Fin m) ℝ (TangentSpace I (f x)))
    (hb : ∀ i, b' i = mfderiv I I f x (b i)) :
    (b.orientation = o.toFun x ↔ b'.orientation = w (f x)) := by
  have hb' : b' = b.map L := by
    ext i; simp [hb, hL]
  rw [hb', Module.Basis.orientation_map, h]
  exact (Orientation.map (Fin m) L).injective.eq_iff.symm

/-- frames push forward along a smooth map with a continuous local right inverse -/
theorem orient_frame_push [IsManifold I ∞ M] [IsManifold I ∞ N] (o : TangentOrientation I M m)
    (w : ∀ y : N, Orientation ℝ (TangentSpace I y) (Fin m)) (f : M → N)
    (hf : ContMDiff I I ∞ f) (g : N → M) (V : Set N) (hV : IsOpen V) (hg : ContinuousOn g V)
    (hfg : ∀ q ∈ V, f (g q) = q) (p : N) (hp : p ∈ V)
    (hw : ∀ q ∈ V, ∃ L : TangentSpace I (g q) ≃ₗ[ℝ] TangentSpace I (f (g q)),
      (∀ v, L v = mfderiv I I f (g q) v) ∧
        w (f (g q)) = Orientation.map (Fin m) L (o.toFun (g q))) :
    ∃ U ∈ 𝓝 p, ∃ v : Fin m → N → TangentBundle I N, (∀ i, ContinuousOn (v i) U) ∧
      ∃ s : Bool, ∀ q ∈ U, ∃ b : Module.Basis (Fin m) ℝ (TangentSpace I q),
        (∀ i, (v i q).proj = q ∧ b i = (v i q).2) ∧ (b.orientation = w q ↔ s) := by
  obtain ⟨U₀, hU₀, v₀, hv₀, s, h⟩ := o.exists_frame (g p)
  have hVp : V ∈ 𝓝 p := hV.mem_nhds hp
  refine ⟨V ∩ g ⁻¹' U₀, Filter.inter_mem hVp (hg.continuousAt hVp hU₀),
    fun i q => tangentMap I I f (v₀ i (g q)), fun i => ?_, s, fun q hq => ?_⟩
  · exact (hf.continuous_tangentMap (by simp)).comp_continuousOn
      ((hv₀ i).comp (hg.mono inter_subset_left) fun q hq => hq.2)
  obtain ⟨L, hL, hwL⟩ := hw q hq.1
  obtain ⟨b, hbv, hbs⟩ := h (g q) hq.2
  have key : ∀ q', f (g q) = q' → ∃ b' : Module.Basis (Fin m) ℝ (TangentSpace I q'),
      (∀ i, (tangentMap I I f (v₀ i (g q))).proj = q' ∧
        b' i = (tangentMap I I f (v₀ i (g q))).2) ∧ (b'.orientation = w q' ↔ s) := by
    rintro q' rfl
    refine ⟨b.map L, fun i => ?_, ?_⟩
    · obtain ⟨hpi, hbi⟩ := hbv i
      rw [Module.Basis.map_apply, hbi]
      generalize v₀ i (g q) = P at hpi ⊢
      obtain ⟨z, u⟩ := P
      cases hpi
      exact ⟨rfl, hL u⟩
    · rw [Module.Basis.orientation_map, hwL, (Orientation.map (Fin m) L).injective.eq_iff]
      exact hbs
  exact key q (hfg q hq.1)

/-- the determinant of a family of vectors, continuous at a point, is continuous there -/
theorem orient_continuousAt_det {X F : Type*} [TopologicalSpace X] [NormedAddCommGroup F]
    [NormedSpace ℝ F] (B : Module.Basis (Fin m) ℝ F) (u : X → Fin m → F)
    {x₀ : X} (h : ∀ i, ContinuousAt (fun z => u z i) x₀) :
    ContinuousAt (fun z => B.det (u z)) x₀ := by
  have := Module.Finite.of_basis B
  simp only [Module.Basis.det_apply]
  have hd : Continuous fun M : Matrix (Fin m) (Fin m) ℝ => M.det := continuous_id.matrix_det
  refine hd.continuousAt.comp (f := fun z => B.toMatrix (u z)) (continuousAt_pi.2 fun i =>
    continuousAt_pi.2 fun j => ?_)
  simp only [Module.Basis.toMatrix_apply]
  exact (LinearMap.continuous_of_finiteDimensional (B.coord i)).continuousAt.comp (h j)

theorem orient_eventually_pos_iff {X : Type*} [TopologicalSpace X] {g : X → ℝ} {x₀ : X}
    (hg : ContinuousAt g x₀) (h0 : g x₀ ≠ 0) : ∀ᶠ z in 𝓝 x₀, (0 < g z ↔ 0 < g x₀) := by
  rcases h0.lt_or_gt with h | h
  · filter_upwards [hg.eventually (gt_mem_nhds h)] with z hz
    exact ⟨fun h' => absurd hz (not_lt.2 h'.le), fun h' => absurd h (not_lt.2 h'.le)⟩
  · filter_upwards [hg.eventually (lt_mem_nhds h)] with z hz
    exact ⟨fun _ => h, fun _ => hz⟩

theorem orient_tri {V : Type*} [AddCommGroup V] [Module ℝ V] {k : ℕ}
    (B : Module.Basis (Fin k) ℝ V) (a b c : Orientation ℝ V (Fin k)) :
    a = c ↔ ((b = c) ↔ (b = a)) := by
  have hn : ∀ x : Orientation ℝ V (Fin k), x ≠ -x := Module.Ray.ne_neg_self
  rcases B.orientation_eq_or_eq_neg a with rfl | rfl <;>
  rcases B.orientation_eq_or_eq_neg b with rfl | rfl <;>
  rcases B.orientation_eq_or_eq_neg c with rfl | rfl <;>
  simp [hn, (hn _).symm]

/-- on one side of a point, the sign of a trivialization frame is locally constant -/
theorem orient_side [IsManifold I ∞ M] [IsManifold I ∞ N] [FiniteDimensional ℝ E]
    (o : TangentOrientation I M m)
    (w : ∀ y : N, Orientation ℝ (TangentSpace I y) (Fin m)) (f : M → N)
    (hf : ContMDiff I I ∞ f) (p : N) (B0 : Module.Basis (Fin m) ℝ E) (x₀ : M) (hx₀ : f x₀ = p)
    (hw : ∀ x, ∃ L : TangentSpace I x ≃ₗ[ℝ] TangentSpace I (f x),
      (∀ v, L v = mfderiv I I f x v) ∧ w (f x) = Orientation.map (Fin m) L (o.toFun x)) :
    ∃ P : Prop, ∀ᶠ x in 𝓝 x₀, ∀ q, f x = q →
      ∀ hx : q ∈ (trivializationAt E (TangentSpace I) p).baseSet,
      ((B0.map ((trivializationAt E (TangentSpace I) p).continuousLinearEquivAt ℝ q
        hx).toLinearEquiv.symm).orientation = w q ↔ P) := by
  set e := trivializationAt E (TangentSpace I) p with he
  have hbase : p ∈ e.baseSet := mem_baseSet_trivializationAt E (TangentSpace I) p
  obtain ⟨U, hU, v, hv, s, h⟩ := o.exists_frame x₀
  let u : M → Fin m → E := fun x i => (e (tangentMap I I f (v i x))).2
  have key : ∀ x ∈ U, ∀ hx : f x ∈ e.baseSet, ∃ d : Module.Basis (Fin m) ℝ E, ⇑d = u x ∧
      ((B0.map (e.continuousLinearEquivAt ℝ (f x) hx).toLinearEquiv.symm).orientation =
        w (f x) ↔ (s = true ↔ 0 < B0.det (u x))) := by
    intro x hxU hx
    obtain ⟨b, hbv, hbs⟩ := h x hxU
    obtain ⟨L, hL, hwL⟩ := hw x
    let T := (e.continuousLinearEquivAt ℝ (f x) hx).toLinearEquiv
    have hd : ⇑((b.map L).map T) = u x := by
      funext i
      simp only [Module.Basis.map_apply, u]
      obtain ⟨hp, hb⟩ := hbv i
      rw [hb]
      generalize v i x = P at hp ⊢
      obtain ⟨q, w⟩ := P
      cases hp
      rw [hL]
      rfl
    refine ⟨_, hd, ?_⟩
    have hB : (B0.map T.symm).map T = B0 := by ext i; simp
    have e1 : (B0.map T.symm).orientation = Orientation.map (Fin m) L (o.toFun x) ↔
        B0.orientation = Orientation.map (Fin m) T (Orientation.map (Fin m) L (o.toFun x)) :=
      ((Orientation.map (Fin m) T).injective.eq_iff).symm.trans
        (by rw [← Module.Basis.orientation_map, hB])
    have e2 : b.orientation = o.toFun x ↔ ((b.map L).map T).orientation =
        Orientation.map (Fin m) T (Orientation.map (Fin m) L (o.toFun x)) := by
      rw [Module.Basis.orientation_map, Module.Basis.orientation_map,
        (Orientation.map (Fin m) T).injective.eq_iff, (Orientation.map (Fin m) L).injective.eq_iff]
    rw [← hd, ← Module.Basis.orientation_eq_iff_det_pos, hwL, e1, ← hbs, e2]
    exact (orient_tri B0 _ ((b.map L).map T).orientation _).trans (iff_congr Iff.rfl eq_comm)
  have hx₀U := mem_of_mem_nhds hU
  have hc : ContinuousAt (fun x => B0.det (u x)) x₀ := by
    refine orient_continuousAt_det B0 u fun i => ?_
    obtain ⟨b₀, hb₀, -⟩ := h x₀ hx₀U
    have hsrc : tangentMap I I f (v i x₀) ∈ e.source := by
      rw [e.mem_source]
      change f (v i x₀).proj ∈ _
      rw [(hb₀ i).1, hx₀]
      exact hbase
    have h1 : ContinuousAt (fun x => tangentMap I I f (v i x)) x₀ :=
      ContinuousAt.comp (g := tangentMap I I f) (hf.continuous_tangentMap (by simp)).continuousAt
        ((hv i).continuousAt hU)
    exact continuous_snd.continuousAt.tendsto.comp ((e.continuousOn.continuousAt
      (e.open_source.mem_nhds hsrc)).tendsto.comp h1)
  obtain ⟨d, hd, -⟩ := key x₀ hx₀U (hx₀ ▸ hbase)
  have h0 : B0.det (u x₀) ≠ 0 := by rw [← hd]; exact (B0.isUnit_det d).ne_zero
  refine ⟨s = true ↔ 0 < B0.det (u x₀), ?_⟩
  filter_upwards [hU, orient_eventually_pos_iff hc h0] with x hxU hpos
  rintro q rfl hx
  obtain ⟨-, -, hk⟩ := key x hxU hx
  rw [hk, hpos]

end orient_gen

variable {n} {Y₀ Y₁ Y₂ : ClosedOrientedManifold.{u} n} {W₁ : Cobordism Y₀ Y₁}
  {W₂ : Cobordism Y₁ Y₂}

/-- the model tangent space -/
abbrev orient_T (n : ℕ) := EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin 1)

/-- an injective endomorphism of the model tangent space as a linear equivalence -/
def orient_L (f : orient_T n →L[ℝ] orient_T n) (hf : Function.Injective f) : orient_T n ≃ₗ[ℝ]
    orient_T n :=
  LinearEquiv.ofInjectiveEndo f.toLinearMap hf

section orient_glue

variable [ChartedSpace (ℍ n) (Glue W₁ W₂)] [IsManifold (𝓑 n) ∞ (Glue W₁ W₂)]

variable (hd₁ : ∀ x, Function.Injective (mfderiv (𝓑 n) (𝓑 n) (j₁ W₁ W₂) x))
  (hd₂ : ∀ x, Function.Injective (mfderiv (𝓑 n) (𝓑 n) (j₂ W₁ W₂) x))

/-- the derivative of `j₁` as a linear equivalence -/
def orient_L₁ (x : W₁.W) : orient_T n ≃ₗ[ℝ] orient_T n := orient_L _ (hd₁ x)
/-- the derivative of `j₂` as a linear equivalence -/
def orient_L₂ (x : W₂.W) : orient_T n ≃ₗ[ℝ] orient_T n := orient_L _ (hd₂ x)

theorem orient_L₁_apply (x : W₁.W) (v) :
    orient_L₁ hd₁ x v = mfderiv (𝓑 n) (𝓑 n) (j₁ W₁ W₂) x v := rfl
theorem orient_L₂_apply (x : W₂.W) (v) :
    orient_L₂ hd₂ x v = mfderiv (𝓑 n) (𝓑 n) (j₂ W₁ W₂) x v := rfl

theorem orient_mem₂ {p : Glue W₁ W₂} (h : p ∉ range (j₁ W₁ W₂)) : p ∈ range (j₂ W₁ W₂) := by
  have := (range_union W₁ W₂).symm ▸ mem_univ p
  exact this.resolve_left h

open Classical in
/-- the glued orientation of the tangent spaces -/
def orient_oF (p : Glue W₁ W₂) : Orientation ℝ (TangentSpace (𝓑 n) p) (Fin (n + 1)) :=
  if h : p ∈ range (j₁ W₁ W₂) then
    Orientation.map (Fin (n + 1)) (orient_L₁ hd₁ h.choose) (W₁.orientation.toFun h.choose)
  else Orientation.map (Fin (n + 1)) (orient_L₂ hd₂ (orient_mem₂ h).choose)
    (W₂.orientation.toFun (orient_mem₂ h).choose)

theorem orient_oF_j₁ (x : W₁.W) : orient_oF hd₁ hd₂ (j₁ W₁ W₂ x) =
    Orientation.map (Fin (n + 1)) (orient_L₁ hd₁ x) (W₁.orientation.toFun x) := by
  have h : j₁ W₁ W₂ x ∈ range (j₁ W₁ W₂) := ⟨x, rfl⟩
  simp only [orient_oF, h, ↓reduceDIte]
  have e := j₁_injective W₁ W₂ h.choose_spec
  generalize h.choose = x' at e ⊢
  subst e; rfl

theorem orient_oF_j₂ (x : W₂.W) (hx : x ∉ range W₂.inclIn) : orient_oF hd₁ hd₂ (j₂ W₁ W₂ x) =
    Orientation.map (Fin (n + 1)) (orient_L₂ hd₂ x) (W₂.orientation.toFun x) := by
  have h : j₂ W₁ W₂ x ∉ range (j₁ W₁ W₂) := by
    rintro ⟨a, ha⟩
    obtain ⟨y, -, rfl⟩ := (j₁_eq_j₂ W₁ W₂).1 ha
    exact hx ⟨y, rfl⟩
  simp only [orient_oF, h, ↓reduceDIte]
  have e := j₂_injective W₁ W₂ (orient_mem₂ h).choose_spec
  generalize (orient_mem₂ h).choose = x' at e ⊢
  subst e; rfl

theorem orient_pres₁ (x : W₁.W) (b : Module.Basis (Fin (n + 1)) ℝ (TangentSpace (𝓑 n) x))
    (b' : Module.Basis (Fin (n + 1)) ℝ (TangentSpace (𝓑 n) (j₁ W₁ W₂ x)))
    (hb : ∀ i, b' i = mfderiv (𝓑 n) (𝓑 n) (j₁ W₁ W₂) x (b i)) :
    (b.orientation = W₁.orientation.toFun x ↔
      b'.orientation = orient_oF hd₁ hd₂ (j₁ W₁ W₂ x)) :=
  orient_pres W₁.orientation (orient_oF hd₁ hd₂) (j₁ W₁ W₂) x (orient_L₁ hd₁ x) (fun _ => rfl)
    (orient_oF_j₁ hd₁ hd₂ x) b b' hb

/-- the two push-forward orientations agree along the seam -/
def orient_SeamAgree : Prop := ∀ y : Y₁,
  Orientation.map (Fin (n + 1)) (orient_L₁ hd₁ (W₁.inclOut y)) (W₁.orientation.toFun (W₁.inclOut
      y)) =
    Orientation.map (Fin (n + 1)) (orient_L₂ hd₂ (W₂.inclIn y)) (W₂.orientation.toFun (W₂.inclIn y))

theorem orient_oF_j₂' (hS : orient_SeamAgree hd₁ hd₂) (x : W₂.W) : orient_oF hd₁ hd₂ (j₂ W₁ W₂ x) =
    Orientation.map (Fin (n + 1)) (orient_L₂ hd₂ x) (W₂.orientation.toFun x) := by
  by_cases hx : x ∈ range W₂.inclIn
  · obtain ⟨y, rfl⟩ := hx
    have e := congrFun (seam W₁ W₂) y
    simp only [Function.comp] at e
    rw [← hS y, ← orient_oF_j₁ hd₁ hd₂]
    rw [e]
  · exact orient_oF_j₂ hd₁ hd₂ x hx

theorem orient_pres₂ (hS : orient_SeamAgree hd₁ hd₂) (x : W₂.W)
    (b : Module.Basis (Fin (n + 1)) ℝ (TangentSpace (𝓑 n) x))
    (b' : Module.Basis (Fin (n + 1)) ℝ (TangentSpace (𝓑 n) (j₂ W₁ W₂ x)))
    (hb : ∀ i, b' i = mfderiv (𝓑 n) (𝓑 n) (j₂ W₁ W₂) x (b i)) :
    (b.orientation = W₂.orientation.toFun x ↔
      b'.orientation = orient_oF hd₁ hd₂ (j₂ W₁ W₂ x)) :=
  orient_pres W₂.orientation (orient_oF hd₁ hd₂) (j₂ W₁ W₂) x (orient_L₂ hd₂ x) (fun _ => rfl)
    (orient_oF_j₂' hd₁ hd₂ hS x) b b' hb

variable (hj₁ : ContMDiff (𝓑 n) (𝓑 n) ∞ (j₁ W₁ W₂)) (hj₂ : ContMDiff (𝓑 n) (𝓑 n) ∞ (j₂ W₁ W₂))

include hj₁ in
theorem orient_frame₁ (x₀ : W₁.W) (hx : x₀ ∈ O₁ W₁) : ∃ U ∈ 𝓝 (j₁ W₁ W₂ x₀),
    ∃ v : Fin (n + 1) → Glue W₁ W₂ → TangentBundle (𝓑 n) (Glue W₁ W₂),
    (∀ i, ContinuousOn (v i) U) ∧ ∃ s : Bool, ∀ q ∈ U,
      ∃ b : Module.Basis (Fin (n + 1)) ℝ (TangentSpace (𝓑 n) q),
        (∀ i, (v i q).proj = q ∧ b i = (v i q).2) ∧ (b.orientation = orient_oF hd₁ hd₂ q ↔ s) := by
  let F := F₁ W₁ W₂ x₀
  refine orient_frame_push W₁.orientation (orient_oF hd₁ hd₂) (j₁ W₁ W₂) hj₁ F.symm F.target
    F.open_target F.continuousOn_symm (fun q hq => F.right_inv hq) _ ⟨x₀, hx, rfl⟩
    fun q hq => ⟨orient_L₁ hd₁ _, fun _ => rfl, orient_oF_j₁ hd₁ hd₂ _⟩

include hj₂ in
theorem orient_frame₂ (x₀ : W₂.W) (hx : x₀ ∈ O₂ W₂) : ∃ U ∈ 𝓝 (j₂ W₁ W₂ x₀),
    ∃ v : Fin (n + 1) → Glue W₁ W₂ → TangentBundle (𝓑 n) (Glue W₁ W₂),
    (∀ i, ContinuousOn (v i) U) ∧ ∃ s : Bool, ∀ q ∈ U,
      ∃ b : Module.Basis (Fin (n + 1)) ℝ (TangentSpace (𝓑 n) q),
        (∀ i, (v i q).proj = q ∧ b i = (v i q).2) ∧ (b.orientation = orient_oF hd₁ hd₂ q ↔ s) := by
  let F := F₂ W₁ W₂ x₀
  refine orient_frame_push W₂.orientation (orient_oF hd₁ hd₂) (j₂ W₁ W₂) hj₂ F.symm F.target
    F.open_target F.continuousOn_symm (fun q hq => F.right_inv hq) _ ⟨x₀, hx, rfl⟩
    fun q hq => ⟨orient_L₂ hd₂ _, fun _ => rfl, ?_⟩
  obtain ⟨x, hx', rfl⟩ := hq
  have e : F.symm (j₂ W₁ W₂ x) = x := F.left_inv hx'
  rw [e]
  exact orient_oF_j₂ hd₁ hd₂ x hx'

/-- a frame of constant sign for `orient_oF` near `p` -/
def orient_HasFrame (p : Glue W₁ W₂) : Prop := ∃ U ∈ 𝓝 p,
    ∃ v : Fin (n + 1) → Glue W₁ W₂ → TangentBundle (𝓑 n) (Glue W₁ W₂),
    (∀ i, ContinuousOn (v i) U) ∧ ∃ s : Bool, ∀ q ∈ U,
      ∃ b : Module.Basis (Fin (n + 1)) ℝ (TangentSpace (𝓑 n) q),
        (∀ i, (v i q).proj = q ∧ b i = (v i q).2) ∧ (b.orientation = orient_oF hd₁ hd₂ q ↔ s)

include hj₁ hj₂ in
/-- the glued orientation, given seam agreement and frames at the seam -/
theorem orient_orientation_of (hS : orient_SeamAgree hd₁ hd₂)
    (hF : ∀ y, orient_HasFrame hd₁ hd₂ (j₁ W₁ W₂ (W₁.inclOut y))) :
    ∃ o : TangentOrientation (𝓑 n) (Glue W₁ W₂) (n + 1),
      W₁.orientation.IsPreservedBy o (j₁ W₁ W₂) ∧ W₂.orientation.IsPreservedBy o (j₂ W₁ W₂) := by
  have hfr : ∀ p, orient_HasFrame hd₁ hd₂ p := by
    intro p
    rcases (range_union W₁ W₂).symm ▸ mem_univ p with ⟨x, rfl⟩ | ⟨x, rfl⟩
    · by_cases hx : x ∈ O₁ W₁
      · exact orient_frame₁ hd₁ hd₂ hj₁ x hx
      · obtain ⟨y, rfl⟩ := not_not.1 hx
        exact hF y
    · by_cases hx : x ∈ O₂ W₂
      · exact orient_frame₂ hd₁ hd₂ hj₂ x hx
      · obtain ⟨y, rfl⟩ := not_not.1 hx
        have e := congrFun (seam W₁ W₂) y
        simp only [Function.comp] at e
        rw [← e]
        exact hF y
  exact ⟨⟨orient_oF hd₁ hd₂, hfr⟩, fun x b b' hb => orient_pres₁ hd₁ hd₂ x b b' hb,
    fun x b b' hb => orient_pres₂ hd₁ hd₂ hS x b b' hb⟩

include hj₁ hj₂ in
/-- the trivialization frame at a seam point has locally constant sign -/
theorem orient_frame_seam (hS : orient_SeamAgree hd₁ hd₂)
    {c₁ : PartialDiffeomorph (𝓑 n) (𝓑 n) (Y₁ × EuclideanHalfSpace 1) W₁.W ∞}
    {c₂ : PartialDiffeomorph (𝓑 n) (𝓑 n) (Y₁ × EuclideanHalfSpace 1) W₂.W ∞}
    (h₁ : IsCollar n W₁.inclOut c₁) (h₂ : IsCollar n W₂.inclIn c₂) (y : Y₁) :
    orient_HasFrame hd₁ hd₂ (j₁ W₁ W₂ (W₁.inclOut y)) := by
  classical
  set p := j₁ W₁ W₂ (W₁.inclOut y) with hpdef
  set e := trivializationAt (orient_T n) (TangentSpace (𝓑 n)) p with he
  have hbase : p ∈ e.baseSet := mem_baseSet_trivializationAt _ (TangentSpace (𝓑 n)) p
  let B0 : Module.Basis (Fin (n + 1)) ℝ (orient_T n) :=
    Module.finBasisOfFinrankEq ℝ (orient_T n) (by simp)
  have hp₂ : j₂ W₁ W₂ (W₂.inclIn y) = p := (congrFun (seam W₁ W₂) y).symm
  obtain ⟨P₁, hP₁⟩ := orient_side W₁.orientation (orient_oF hd₁ hd₂) (j₁ W₁ W₂) hj₁ p B0
    (W₁.inclOut y) rfl fun x => ⟨orient_L₁ hd₁ x, fun _ => rfl, orient_oF_j₁ hd₁ hd₂ x⟩
  obtain ⟨P₂, hP₂⟩ := orient_side W₂.orientation (orient_oF hd₁ hd₂) (j₂ W₁ W₂) hj₂ p B0
    (W₂.inclIn y) hp₂ fun x => ⟨orient_L₂ hd₂ x, fun _ => rfl, orient_oF_j₂' hd₁ hd₂ hS x⟩
  have hP : P₁ ↔ P₂ :=
    ((hP₁.self_of_nhds p rfl hbase).symm).trans (hP₂.self_of_nhds p hp₂ hbase)
  let G : Set (Y₁ × ℝ) := (fun z => c₁ (z.1, hp z.2)) ⁻¹' {x | ∀ q, j₁ W₁ W₂ x = q →
      ∀ hx : q ∈ e.baseSet, ((B0.map (e.continuousLinearEquivAt ℝ q
        hx).toLinearEquiv.symm).orientation = orient_oF hd₁ hd₂ q ↔ P₁)} ∩
    (fun z => c₂ (z.1, hp z.2)) ⁻¹' {x | ∀ q, j₂ W₁ W₂ x = q →
      ∀ hx : q ∈ e.baseSet, ((B0.map (e.continuousLinearEquivAt ℝ q
        hx).toLinearEquiv.symm).orientation = orient_oF hd₁ hd₂ q ↔ P₂)}
  have hcont₁ : Continuous fun z : Y₁ × ℝ => c₁ (z.1, hp z.2) :=
    (continuous_c₁ h₁ h₂).comp (continuous_fst.prodMk (continuous_hp.comp continuous_snd))
  have hcont₂ : Continuous fun z : Y₁ × ℝ => c₂ (z.1, hp z.2) :=
    (continuous_c₂ h₁ h₂).comp (continuous_fst.prodMk (continuous_hp.comp continuous_snd))
  have hG : G ∈ 𝓝 (y, (0 : ℝ)) := by
    refine Filter.inter_mem (hcont₁.continuousAt.preimage_mem_nhds ?_)
      (hcont₂.continuousAt.preimage_mem_nhds ?_)
    · simp only [hp_zero, h₁.2]; exact hP₁
    · simp only [hp_zero, h₂.2]; exact hP₂
  have hb0 : b c₁ c₂ (y, 0) = p := by rw [b_of_nonpos h₁ h₂ le_rfl, hp_zero, h₁.2]
  have hU : b c₁ c₂ '' G ∈ 𝓝 p := hb0 ▸ (isOpenMap_b h₁ h₂).image_mem_nhds hG
  refine ⟨b c₁ c₂ '' G ∩ e.baseSet, Filter.inter_mem hU (e.open_baseSet.mem_nhds hbase),
    fun i q => e.toOpenPartialHomeomorph.symm (q, B0 i),
    fun i => e.continuousOn_symm_prodMk_left.mono inter_subset_right, decide P₁,
    fun q (hq : q ∈ b c₁ c₂ '' G ∩ e.baseSet) =>
      ⟨B0.map (e.continuousLinearEquivAt ℝ q hq.2).toLinearEquiv.symm,
      fun i => ?_, ?_⟩⟩
  · beta_reduce
    rw [e.symm_apply_eq_mk_continuousLinearEquivAt_symm (R := ℝ) q hq.2]
    exact ⟨rfl, rfl⟩
  · rw [decide_eq_true_iff]
    obtain ⟨⟨z, t⟩, ⟨hz₁, hz₂⟩, rfl⟩ := hq.1
    rcases le_total t 0 with ht | ht
    · exact hz₁ _ (b_of_nonpos h₁ h₂ ht).symm hq.2
    · exact (hz₂ _ (b_of_nonneg h₁ h₂ ht).symm hq.2).trans hP.symm

end orient_glue

/-- the glued manifold is oriented compatibly with both pieces, given seam agreement -/
theorem orient_orientation_seam
    {c₁ : PartialDiffeomorph (𝓑 n) (𝓑 n) (Y₁ × EuclideanHalfSpace 1) W₁.W ∞}
    {c₂ : PartialDiffeomorph (𝓑 n) (𝓑 n) (Y₁ × EuclideanHalfSpace 1) W₂.W ∞}
    (h₁ : IsCollar n W₁.inclOut c₁) (h₂ : IsCollar n W₂.inclIn c₂) :
    letI := chartedSpace h₁ h₂
    haveI := isManifold h₁ h₂
    ∀ (hj₁ : ContMDiff (𝓑 n) (𝓑 n) ∞ (j₁ W₁ W₂))
      (hd₁ : ∀ x, Function.Injective (mfderiv (𝓑 n) (𝓑 n) (j₁ W₁ W₂) x))
      (hj₂ : ContMDiff (𝓑 n) (𝓑 n) ∞ (j₂ W₁ W₂))
      (hd₂ : ∀ x, Function.Injective (mfderiv (𝓑 n) (𝓑 n) (j₂ W₁ W₂) x)),
      orient_SeamAgree hd₁ hd₂ →
      ∃ o : TangentOrientation (𝓑 n) (Glue W₁ W₂) (n + 1),
        W₁.orientation.IsPreservedBy o (j₁ W₁ W₂) ∧
          W₂.orientation.IsPreservedBy o (j₂ W₁ W₂) := by
  let := chartedSpace h₁ h₂
  have := isManifold h₁ h₂
  intro hj₁ hd₁ hj₂ hd₂ hS
  exact orient_orientation_of hd₁ hd₂ hj₁ hj₂ hS
    (orient_frame_seam hd₁ hd₂ hj₁ hj₂ hS h₁ h₂)

end Gluing

namespace Gluing

section struct_gen

variable {n : ℕ} {M X : Type*} [TopologicalSpace M] [ChartedSpace (ℍ n) M]
  [IsManifold (𝓑 n) ∞ M] [TopologicalSpace X] [ChartedSpace (ℍ n) X] [IsManifold (𝓑 n) ∞ X]

omit [IsManifold (𝓑 n) ∞ X] in
/-- a chart domain whose charts lie in the maximal atlas is smooth both ways -/
theorem struct_smooth (F : OpenPartialHomeomorph M X)
    (hF : ∀ x, F.symm ≫ₕ chartAt (ℍ n) x ∈ IsManifold.maximalAtlas (𝓑 n) ∞ X) :
    ContMDiffOn (𝓑 n) (𝓑 n) ∞ F F.source ∧ ContMDiffOn (𝓑 n) (𝓑 n) ∞ F.symm F.target := by
  constructor
  · intro z hz
    have he := hF z
    have hzt : chartAt (ℍ n) z z ∈ (F.symm ≫ₕ chartAt (ℍ n) z).target := by
      simp only [mfld_simps, hz]
    have hA : ContMDiffAt (𝓑 n) (𝓑 n) ∞ (F.symm ≫ₕ chartAt (ℍ n) z).symm
        (chartAt (ℍ n) z z) :=
      (contMDiffOn_symm_of_mem_maximalAtlas he _ hzt).contMDiffAt
        ((F.symm ≫ₕ chartAt (ℍ n) z).open_target.mem_nhds hzt)
    have hB : ContMDiffAt (𝓑 n) (𝓑 n) ∞ (chartAt (ℍ n) z) z :=
      contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas z)
        (mem_chart_source _ z)
    refine ((hA.comp z hB).congr_of_eventuallyEq ?_).contMDiffWithinAt
    filter_upwards [(chartAt (ℍ n) z).open_source.mem_nhds (mem_chart_source _ z)] with w hw
    show F w = F ((chartAt (ℍ n) z).symm (chartAt (ℍ n) z w))
    rw [(chartAt (ℍ n) z).left_inv hw]
  · intro p hp
    set z := F.symm p
    have he := hF z
    have hzs : p ∈ (F.symm ≫ₕ chartAt (ℍ n) z).source := by
      simp only [mfld_simps, hp, mem_chart_source, and_self, z]
    have hA : ContMDiffAt (𝓑 n) (𝓑 n) ∞ (F.symm ≫ₕ chartAt (ℍ n) z) p :=
      contMDiffAt_of_mem_maximalAtlas he hzs
    have hB : ContMDiffAt (𝓑 n) (𝓑 n) ∞ (chartAt (ℍ n) z).symm (chartAt (ℍ n) z z) :=
      contMDiffAt_symm_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas z)
        ((chartAt (ℍ n) z).map_source (mem_chart_source _ z))
    refine ((hB.comp p hA).congr_of_eventuallyEq ?_).contMDiffWithinAt
    filter_upwards [(F.symm ≫ₕ chartAt (ℍ n) z).open_source.mem_nhds hzs] with w hw
    show F.symm w = (chartAt (ℍ n) z).symm (chartAt (ℍ n) z (F.symm w))
    exact ((chartAt (ℍ n) z).left_inv hw.2).symm

/-- the partial diffeomorphism of a chart domain -/
def struct_pd (F : OpenPartialHomeomorph M X)
    (hF : ∀ x, F.symm ≫ₕ chartAt (ℍ n) x ∈ IsManifold.maximalAtlas (𝓑 n) ∞ X) :
    PartialDiffeomorph (𝓑 n) (𝓑 n) M X ∞ where
  toPartialEquiv := F.toPartialEquiv
  open_source := F.open_source
  open_target := F.open_target
  contMDiffOn_toFun := (struct_smooth F hF).1
  contMDiffOn_invFun := (struct_smooth F hF).2

theorem struct_ld (F : OpenPartialHomeomorph M X)
    (hF : ∀ x, F.symm ≫ₕ chartAt (ℍ n) x ∈ IsManifold.maximalAtlas (𝓑 n) ∞ X)
    {f : M → X} (hf : ∀ x, f x = F x) {x : M} (hx : x ∈ F.source) :
    IsLocalDiffeomorphAt (𝓑 n) (𝓑 n) ∞ f x :=
  ⟨struct_pd F hF, hx, fun z _ => hf z⟩

theorem struct_inj {f : M → X} {x : M} (hf : IsLocalDiffeomorphAt (𝓑 n) (𝓑 n) ∞ f x) :
    Function.Injective (mfderiv (𝓑 n) (𝓑 n) f x) := by
  rw [← hf.mfderivToContinuousLinearEquiv_coe (by simp)]
  exact (hf.mfderivToContinuousLinearEquiv (by simp)).injective

/-- a chart domain whose charts lie in the maximal atlas, composed with a chart of the maximal
atlas, lies in the maximal atlas -/
theorem struct_trans_mem (F : OpenPartialHomeomorph M X)
    (hF : ∀ x, F.symm ≫ₕ chartAt (ℍ n) x ∈ IsManifold.maximalAtlas (𝓑 n) ∞ X)
    {ψ : OpenPartialHomeomorph M (ℍ n)} (hψ : ψ ∈ IsManifold.maximalAtlas (𝓑 n) ∞ M) :
    F.symm ≫ₕ ψ ∈ IsManifold.maximalAtlas (𝓑 n) ∞ X := by
  rw [IsManifold.mem_maximalAtlas_iff_contMDiffOn]
  obtain ⟨h1, h2⟩ := struct_smooth F hF
  constructor
  · exact (contMDiffOn_of_mem_maximalAtlas hψ).comp (h2.mono fun p hp => hp.1)
      fun p hp => hp.2
  · rw [OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm, OpenPartialHomeomorph.symm_symm]
    exact h1.comp (contMDiffOn_symm_of_mem_maximalAtlas hψ |>.mono fun p hp => hp.1)
      fun p hp => hp.2

end struct_gen

section struct_e

/-- a map of the half-line with a left inverse to the model vector space has injective
derivative -/
theorem struct_inj_of_left {e : EuclideanHalfSpace 1 → EuclideanHalfSpace 1}
    {L : EuclideanHalfSpace 1 → EuclideanSpace ℝ (Fin 1)} (s : EuclideanHalfSpace 1)
    (he : MDifferentiableAt (𝓡∂ 1) (𝓡∂ 1) e s)
    (hL : MDifferentiableAt (𝓡∂ 1) 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)) L (e s))
    (hLe : L ∘ e = ⇑(𝓡∂ 1)) : Function.Injective (mfderiv (𝓡∂ 1) (𝓡∂ 1) e s) := by
  intro v w hvw
  have h := congrArg (mfderiv (𝓡∂ 1) 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)) L (e s)) hvw
  rw [← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.comp_apply,
    ← mfderiv_comp s hL he, hLe, (𝓡∂ 1).hasMFDerivAt.mfderiv] at h
  exact h

theorem struct_md_log (κ : ℝ) (u : EuclideanHalfSpace 1) (hu : 0 < u.1 0) :
    MDifferentiableAt (𝓡∂ 1) 𝓘(ℝ, EuclideanSpace ℝ (Fin 1))
      (fun u : EuclideanHalfSpace 1 => EuclideanSpace.single (0 : Fin 1) (κ * Real.log (u.1 0)))
      u := by
  have h := contDiff_single_comp (ψ := fun r => κ * Real.log r) (t := Ioi 0)
    (fun r hr => (contDiffAt_const.mul (Real.contDiffAt_log.2 (ne_of_gt hr))).contDiffWithinAt)
  have ho : IsOpen {v : EuclideanSpace ℝ (Fin 1) | v 0 ∈ Ioi (0 : ℝ)} :=
    isOpen_lt continuous_const ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 1) 0).continuous)
  have h2 := (h.contDiffAt (ho.mem_nhds (show u.1 0 ∈ Ioi (0 : ℝ) from hu))).contMDiffAt
  exact ((h2.comp u ((𝓡∂ 1).contMDiff u)).mdifferentiableAt (by simp))

theorem struct_inj_eN (s : EuclideanHalfSpace 1) :
    Function.Injective (mfderiv (𝓡∂ 1) (𝓡∂ 1)
      (fun s : EuclideanHalfSpace 1 => expH (-(s.1 0))) s) := by
  refine struct_inj_of_left s ((cmd_eN s).mdifferentiableAt (by simp))
    (struct_md_log (-1) _ (by rw [expH_coord]; exact Real.exp_pos _)) ?_
  funext s; ext i; fin_cases i
  simp [expH_coord]

theorem struct_inj_eP (s : EuclideanHalfSpace 1) :
    Function.Injective (mfderiv (𝓡∂ 1) (𝓡∂ 1)
      (fun s : EuclideanHalfSpace 1 => expH (s.1 0)) s) := by
  refine struct_inj_of_left s ((cmd_eP s).mdifferentiableAt (by simp))
    (struct_md_log 1 _ (by rw [expH_coord]; exact Real.exp_pos _)) ?_
  funext s; ext i; fin_cases i
  simp [expH_coord]

theorem struct_interior {n : ℕ} {Y : ClosedOrientedManifold.{u} n} {p : Y × EuclideanHalfSpace 1}
    (hp : 0 < p.2.1 0) : (𝓑 n).IsInteriorPoint p := by
  change p ∈ (𝓑 n).interior (Y × EuclideanHalfSpace 1)
  rw [ModelWithCorners.interior_prod]
  refine ⟨BoundarylessManifold.isInteriorPoint, ?_⟩
  change (𝓡∂ 1).IsInteriorPoint p.2
  unfold ModelWithCorners.IsInteriorPoint
  rw [extChartAt_self_eq, interior_range_modelWithCornersEuclideanHalfSpace]
  exact hp

end struct_e

section struct_glue

variable {n : ℕ} {Y₀ Y₁ Y₂ : ClosedOrientedManifold.{u} n} {W₁ : Cobordism Y₀ Y₁}
  {W₂ : Cobordism Y₁ Y₂}
  {c₁ : PartialDiffeomorph (𝓑 n) (𝓑 n) (Y₁ × EuclideanHalfSpace 1) W₁.W ∞}
  {c₂ : PartialDiffeomorph (𝓑 n) (𝓑 n) (Y₁ × EuclideanHalfSpace 1) W₂.W ∞}
  (h₁ : IsCollar n W₁.inclOut c₁) (h₂ : IsCollar n W₂.inclIn c₂)
  [ChartedSpace (ℍ n) (Glue W₁ W₂)] [IsManifold (𝓑 n) ∞ (Glue W₁ W₂)]
  (hA₁ : ∀ a x : W₁.W, (F₁ W₁ W₂ a).symm ≫ₕ chartAt (ℍ n) x ∈
    IsManifold.maximalAtlas (𝓑 n) ∞ (Glue W₁ W₂))
  (hA₂ : ∀ a x : W₂.W, (F₂ W₁ W₂ a).symm ≫ₕ chartAt (ℍ n) x ∈
    IsManifold.maximalAtlas (𝓑 n) ∞ (Glue W₁ W₂))
  (hA₃ : ∀ a x : Y₁ × EuclideanHalfSpace 1, (F₃ h₁ h₂ a).symm ≫ₕ chartAt (ℍ n) x ∈
    IsManifold.maximalAtlas (𝓑 n) ∞ (Glue W₁ W₂))

/-- the seam coordinate change on the first piece -/
def struct_ψ₁ : Y₁ × EuclideanHalfSpace 1 → Y₁ × EuclideanHalfSpace 1 :=
  Prod.map id fun s : EuclideanHalfSpace 1 => expH (-(s.1 0))

/-- the seam coordinate change on the second piece -/
def struct_ψ₂ : Y₁ × EuclideanHalfSpace 1 → Y₁ × EuclideanHalfSpace 1 :=
  Prod.map id fun s : EuclideanHalfSpace 1 => expH (s.1 0)

omit [ChartedSpace (ℍ n) (Glue W₁ W₂)] [IsManifold (𝓑 n) ∞ (Glue W₁ W₂)] in
include h₁ h₂ in
theorem struct_j₁_eq {w : W₁.W} (hw : w ∈ c₁.target) :
    g₃ (c₁ := c₁) (c₂ := c₂) (struct_ψ₁ (c₁.symm w)) = j₁ W₁ W₂ w := by
  simp only [g₃, struct_ψ₁, Prod.map_fst, Prod.map_snd, id, expH_coord, Real.log_exp]
  rw [b_of_nonpos h₁ h₂ (neg_nonpos.2 (c₁.symm w).2.2), hp_neg_coord]
  exact congrArg _ (c₁.toPartialEquiv.right_inv hw)

omit [ChartedSpace (ℍ n) (Glue W₁ W₂)] [IsManifold (𝓑 n) ∞ (Glue W₁ W₂)] in
include h₁ h₂ in
theorem struct_j₂_eq {w : W₂.W} (hw : w ∈ c₂.target) :
    g₃ (c₁ := c₁) (c₂ := c₂) (struct_ψ₂ (c₂.symm w)) = j₂ W₁ W₂ w := by
  simp only [g₃, struct_ψ₂, Prod.map_fst, Prod.map_snd, id, expH_coord, Real.log_exp]
  rw [b_of_nonneg h₁ h₂ (c₂.symm w).2.2, hp_coord_self]
  exact congrArg _ (c₂.toPartialEquiv.right_inv hw)

omit [ChartedSpace (ℍ n) (Glue W₁ W₂)] [IsManifold (𝓑 n) ∞ (Glue W₁ W₂)] in
theorem struct_mem_S₃₁ (p : Y₁ × EuclideanHalfSpace 1) : struct_ψ₁ p ∈ S₃ (Y₁ := Y₁) := by
  show 0 < (expH _).1 0; rw [expH_coord]; exact Real.exp_pos _

omit [ChartedSpace (ℍ n) (Glue W₁ W₂)] [IsManifold (𝓑 n) ∞ (Glue W₁ W₂)] in
theorem struct_mem_S₃₂ (p : Y₁ × EuclideanHalfSpace 1) : struct_ψ₂ p ∈ S₃ (Y₁ := Y₁) := by
  show 0 < (expH _).1 0; rw [expH_coord]; exact Real.exp_pos _

include hA₁ in
theorem struct_ld₁ {x : W₁.W} (hx : x ∈ O₁ W₁) :
    IsLocalDiffeomorphAt (𝓑 n) (𝓑 n) ∞ (j₁ W₁ W₂) x :=
  struct_ld (F₁ W₁ W₂ x) (hA₁ x) (fun _ => rfl) hx

include hA₂ in
theorem struct_ld₂ {x : W₂.W} (hx : x ∈ O₂ W₂) :
    IsLocalDiffeomorphAt (𝓑 n) (𝓑 n) ∞ (j₂ W₁ W₂) x :=
  struct_ld (F₂ W₁ W₂ x) (hA₂ x) (fun _ => rfl) hx

include hA₃ in
theorem struct_ld₃ {p : Y₁ × EuclideanHalfSpace 1} (hp : p ∈ S₃ (Y₁ := Y₁)) :
    IsLocalDiffeomorphAt (𝓑 n) (𝓑 n) ∞ (F₃ h₁ h₂ p) p :=
  struct_ld (F₃ h₁ h₂ p) (hA₃ p) (fun _ => rfl) hp

include hA₃ in
theorem struct_seam₁ {x : W₁.W} (hx : x ∈ c₁.target) :
    j₁ W₁ W₂ =ᶠ[𝓝 x] F₃ h₁ h₂ (struct_ψ₁ (c₁.symm x)) ∘ (struct_ψ₁ ∘ c₁.symm) := by
  filter_upwards [c₁.open_target.mem_nhds hx] with w hw
  exact (struct_j₁_eq h₁ h₂ hw).symm

include hA₃ in
theorem struct_seam₂ {x : W₂.W} (hx : x ∈ c₂.target) :
    j₂ W₁ W₂ =ᶠ[𝓝 x] F₃ h₁ h₂ (struct_ψ₂ (c₂.symm x)) ∘ (struct_ψ₂ ∘ c₂.symm) := by
  filter_upwards [c₂.open_target.mem_nhds hx] with w hw
  exact (struct_j₂_eq h₁ h₂ hw).symm

include hA₃ in
theorem struct_F₃_at {q p : Y₁ × EuclideanHalfSpace 1} (hp : p ∈ S₃ (Y₁ := Y₁)) :
    ContMDiffAt (𝓑 n) (𝓑 n) ∞ (F₃ h₁ h₂ q) p :=
  ((struct_smooth (F₃ h₁ h₂ q) (hA₃ q)).1 p hp).contMDiffAt (isOpen_S₃.mem_nhds hp)

include hA₃ in
theorem struct_cmd₁_seam {x : W₁.W} (hx : x ∈ c₁.target) :
    ContMDiffAt (𝓑 n) (𝓑 n) ∞ (j₁ W₁ W₂) x := by
  refine ContMDiffAt.congr_of_eventuallyEq ?_ (struct_seam₁ h₁ h₂ hA₃ hx)
  refine (struct_F₃_at h₁ h₂ hA₃ (struct_mem_S₃₁ _)).comp x ?_
  exact (contMDiff_id.prodMap cmd_eN _).comp x
    ((c₁.symm.contMDiffOn_toFun x hx).contMDiffAt (c₁.open_target.mem_nhds hx))

include hA₃ in
theorem struct_cmd₂_seam {x : W₂.W} (hx : x ∈ c₂.target) :
    ContMDiffAt (𝓑 n) (𝓑 n) ∞ (j₂ W₁ W₂) x := by
  refine ContMDiffAt.congr_of_eventuallyEq ?_ (struct_seam₂ h₁ h₂ hA₃ hx)
  refine (struct_F₃_at h₁ h₂ hA₃ (struct_mem_S₃₂ _)).comp x ?_
  exact (contMDiff_id.prodMap cmd_eP _).comp x
    ((c₂.symm.contMDiffOn_toFun x hx).contMDiffAt (c₂.open_target.mem_nhds hx))

omit [ChartedSpace (ℍ n) (Glue W₁ W₂)] [IsManifold (𝓑 n) ∞ (Glue W₁ W₂)] in
include h₁ h₂ in
theorem struct_out_mem {x : W₁.W} (hx : x ∉ O₁ W₁) : x ∈ c₁.target := by
  obtain ⟨y, rfl⟩ := not_not.1 hx
  rw [← h₁.2 y]; exact c₁.map_source (h₁.1 ▸ mem_univ _)

omit [ChartedSpace (ℍ n) (Glue W₁ W₂)] [IsManifold (𝓑 n) ∞ (Glue W₁ W₂)] in
include h₁ h₂ in
theorem struct_in_mem {x : W₂.W} (hx : x ∉ O₂ W₂) : x ∈ c₂.target := by
  obtain ⟨y, rfl⟩ := not_not.1 hx
  rw [← h₂.2 y]; exact c₂.map_source (h₂.1 ▸ mem_univ _)

include hA₁ hA₃ in
theorem struct_contMDiff_j₁ : ContMDiff (𝓑 n) (𝓑 n) ∞ (j₁ W₁ W₂) := fun x => by
  by_cases hx : x ∈ O₁ W₁
  · exact (struct_ld₁ hA₁ hx).contMDiffAt
  · exact struct_cmd₁_seam h₁ h₂ hA₃ (struct_out_mem h₁ h₂ hx)

include hA₂ hA₃ in
theorem struct_contMDiff_j₂ : ContMDiff (𝓑 n) (𝓑 n) ∞ (j₂ W₁ W₂) := fun x => by
  by_cases hx : x ∈ O₂ W₂
  · exact (struct_ld₂ hA₂ hx).contMDiffAt
  · exact struct_cmd₂_seam h₁ h₂ hA₃ (struct_in_mem h₁ h₂ hx)

theorem struct_inj_ψ₁ (p : Y₁ × EuclideanHalfSpace 1) :
    Function.Injective (mfderiv (𝓑 n) (𝓑 n) struct_ψ₁ p) := by
  unfold struct_ψ₁
  rw [mfderiv_prodMap mdifferentiableAt_id ((cmd_eN p.2).mdifferentiableAt (by simp)),
    mfderiv_id]
  intro v w h
  have h' := congrArg Prod.fst h
  have h'' := congrArg Prod.snd h
  exact Prod.ext h' (struct_inj_eN _ h'')

theorem struct_inj_ψ₂ (p : Y₁ × EuclideanHalfSpace 1) :
    Function.Injective (mfderiv (𝓑 n) (𝓑 n) struct_ψ₂ p) := by
  unfold struct_ψ₂
  rw [mfderiv_prodMap mdifferentiableAt_id ((cmd_eP p.2).mdifferentiableAt (by simp)),
    mfderiv_id]
  intro v w h
  have h' := congrArg Prod.fst h
  have h'' := congrArg Prod.snd h
  exact Prod.ext h' (struct_inj_eP _ h'')

include hA₃ in
theorem struct_inj₁_seam {x : W₁.W} (hx : x ∈ c₁.target) :
    Function.Injective (mfderiv (𝓑 n) (𝓑 n) (j₁ W₁ W₂) x) := by
  have hc : IsLocalDiffeomorphAt (𝓑 n) (𝓑 n) ∞ c₁.symm x := ⟨c₁.symm, hx, fun _ _ => rfl⟩
  have hψ : MDifferentiableAt (𝓑 n) (𝓑 n) struct_ψ₁ (c₁.symm x) :=
    (contMDiff_id.prodMap cmd_eN _).mdifferentiableAt (by simp)
  have hF := (struct_F₃_at h₁ h₂ hA₃ (q := struct_ψ₁ (c₁.symm x)) (struct_mem_S₃₁ (c₁.symm x)))
  rw [(struct_seam₁ h₁ h₂ hA₃ hx).mfderiv_eq,
    mfderiv_comp x (hF.mdifferentiableAt (by simp)) (hψ.comp x (hc.mdifferentiableAt (by simp))),
    mfderiv_comp x hψ (hc.mdifferentiableAt (by simp))]
  exact (struct_inj (struct_ld₃ h₁ h₂ hA₃ (struct_mem_S₃₁ _))).comp
    ((struct_inj_ψ₁ _).comp (struct_inj hc))

include hA₃ in
theorem struct_inj₂_seam {x : W₂.W} (hx : x ∈ c₂.target) :
    Function.Injective (mfderiv (𝓑 n) (𝓑 n) (j₂ W₁ W₂) x) := by
  have hc : IsLocalDiffeomorphAt (𝓑 n) (𝓑 n) ∞ c₂.symm x := ⟨c₂.symm, hx, fun _ _ => rfl⟩
  have hψ : MDifferentiableAt (𝓑 n) (𝓑 n) struct_ψ₂ (c₂.symm x) :=
    (contMDiff_id.prodMap cmd_eP _).mdifferentiableAt (by simp)
  have hF := (struct_F₃_at h₁ h₂ hA₃ (q := struct_ψ₂ (c₂.symm x)) (struct_mem_S₃₂ (c₂.symm x)))
  rw [(struct_seam₂ h₁ h₂ hA₃ hx).mfderiv_eq,
    mfderiv_comp x (hF.mdifferentiableAt (by simp)) (hψ.comp x (hc.mdifferentiableAt (by simp))),
    mfderiv_comp x hψ (hc.mdifferentiableAt (by simp))]
  exact (struct_inj (struct_ld₃ h₁ h₂ hA₃ (struct_mem_S₃₂ _))).comp
    ((struct_inj_ψ₂ _).comp (struct_inj hc))

include hA₁ hA₃ in
theorem struct_inj_j₁ (x : W₁.W) : Function.Injective (mfderiv (𝓑 n) (𝓑 n) (j₁ W₁ W₂) x) := by
  by_cases hx : x ∈ O₁ W₁
  · exact struct_inj (struct_ld₁ hA₁ hx)
  · exact struct_inj₁_seam h₁ h₂ hA₃ (struct_out_mem h₁ h₂ hx)

include hA₂ hA₃ in
theorem struct_inj_j₂ (x : W₂.W) : Function.Injective (mfderiv (𝓑 n) (𝓑 n) (j₂ W₁ W₂) x) := by
  by_cases hx : x ∈ O₂ W₂
  · exact struct_inj (struct_ld₂ hA₂ hx)
  · exact struct_inj₂_seam h₁ h₂ hA₃ (struct_in_mem h₁ h₂ hx)

include hA₃ in
theorem struct_not_bd₃ {p : Y₁ × EuclideanHalfSpace 1} (hp : p ∈ S₃ (Y₁ := Y₁)) :
    g₃ (c₁ := c₁) (c₂ := c₂) p ∉ (𝓑 n).boundary (Glue W₁ W₂) := by
  have h := ((struct_ld₃ h₁ h₂ hA₃ hp).isInteriorPoint_iff (by simp)).1 (struct_interior hp)
  exact ((𝓑 n).isInteriorPoint_iff_not_isBoundaryPoint _).1 h

omit [ChartedSpace (ℍ n) (Glue W₁ W₂)] [IsManifold (𝓑 n) ∞ (Glue W₁ W₂)] in
theorem struct_in_O₁ (y : Y₀) : W₁.inclIn y ∈ O₁ W₁ := fun h =>
  Set.disjoint_left.1 W₁.disjoint_range ⟨y, rfl⟩ h

omit [ChartedSpace (ℍ n) (Glue W₁ W₂)] [IsManifold (𝓑 n) ∞ (Glue W₁ W₂)] in
theorem struct_out_O₂ (y : Y₂) : W₂.inclOut y ∈ O₂ W₂ := fun h =>
  Set.disjoint_left.1 W₂.disjoint_range h ⟨y, rfl⟩

include hA₁ hA₂ hA₃ in
theorem struct_boundary : (𝓑 n).boundary (Glue W₁ W₂) =
    range (j₁ W₁ W₂ ∘ W₁.inclIn) ∪ range (j₂ W₁ W₂ ∘ W₂.inclOut) := by
  ext p; constructor
  · intro hp
    rcases cover h₁ h₂ p with ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩ | ⟨q, hq, rfl⟩
    · have h := ((struct_ld₁ hA₁ hx).isBoundaryPoint_iff (by simp)).2 hp
      change x ∈ (𝓑 n).boundary W₁.W at h
      rw [← W₁.range_union] at h
      rcases h with ⟨y, rfl⟩ | ⟨y, rfl⟩
      · exact Or.inl ⟨y, rfl⟩
      · exact absurd ⟨y, rfl⟩ hx
    · have h := ((struct_ld₂ hA₂ hx).isBoundaryPoint_iff (by simp)).2 hp
      change x ∈ (𝓑 n).boundary W₂.W at h
      rw [← W₂.range_union] at h
      rcases h with ⟨y, rfl⟩ | ⟨y, rfl⟩
      · exact absurd ⟨y, rfl⟩ hx
      · exact Or.inr ⟨y, rfl⟩
    · exact absurd hp (struct_not_bd₃ h₁ h₂ hA₃ hq)
  · rintro (⟨y, rfl⟩ | ⟨y, rfl⟩)
    · refine ((struct_ld₁ hA₁ (struct_in_O₁ y)).isBoundaryPoint_iff (by simp)).1 ?_
      change W₁.inclIn y ∈ (𝓑 n).boundary W₁.W
      rw [← W₁.range_union]; exact Or.inl ⟨y, rfl⟩
    · refine ((struct_ld₂ hA₂ (struct_out_O₂ y)).isBoundaryPoint_iff (by simp)).1 ?_
      change W₂.inclOut y ∈ (𝓑 n).boundary W₂.W
      rw [← W₂.range_union]; exact Or.inr ⟨y, rfl⟩

include hA₁ in
theorem struct_emb₁ : IsSmoothEmbedding (𝓡 n) (𝓑 n) ∞ (j₁ W₁ W₂ ∘ W₁.inclIn) := by
  refine ⟨?_, (isClosedEmbedding_j₁ W₁ W₂).isEmbedding.comp
    W₁.isSmoothEmbedding_inclIn.isEmbedding⟩
  obtain ⟨F, i1, i2, h⟩ := W₁.isSmoothEmbedding_inclIn.isImmersion
  refine ⟨F, i1, i2, fun y => ?_⟩
  have hy := h y
  have hO : ∀ z, (F₁ W₁ W₂ (W₁.inclIn y)).symm (j₁ W₁ W₂ (W₁.inclIn z)) = W₁.inclIn z :=
    fun z => (F₁ W₁ W₂ _).left_inv (struct_in_O₁ z)
  have hS : ∀ z, W₁.inclIn z ∈ hy.codChart.source → j₁ W₁ W₂ (W₁.inclIn z) ∈
      ((F₁ W₁ W₂ (W₁.inclIn y)).symm ≫ₕ hy.codChart).source := fun z hz => by
    rw [OpenPartialHomeomorph.trans_source]
    exact ⟨⟨_, struct_in_O₁ z, rfl⟩, by rw [mem_preimage, hO]; exact hz⟩
  refine IsImmersionAtOfComplement.mk_of_charts hy.equiv hy.domChart _ hy.mem_domChart_source
    (hS y hy.mem_codChart_source) hy.domChart_mem_maximalAtlas
    (struct_trans_mem _ (hA₁ _) hy.codChart_mem_maximalAtlas)
    (fun z hz => hS _ (hy.source_subset_preimage_source hz)) ?_
  intro z hz
  rw [← hy.writtenInCharts hz]
  simp only [Function.comp_apply, OpenPartialHomeomorph.extend_coe,
    OpenPartialHomeomorph.coe_trans, hO]

include hA₂ in
theorem struct_emb₂ : IsSmoothEmbedding (𝓡 n) (𝓑 n) ∞ (j₂ W₁ W₂ ∘ W₂.inclOut) := by
  refine ⟨?_, (isClosedEmbedding_j₂ W₁ W₂).isEmbedding.comp
    W₂.isSmoothEmbedding_inclOut.isEmbedding⟩
  obtain ⟨F, i1, i2, h⟩ := W₂.isSmoothEmbedding_inclOut.isImmersion
  refine ⟨F, i1, i2, fun y => ?_⟩
  have hy := h y
  have hO : ∀ z, (F₂ W₁ W₂ (W₂.inclOut y)).symm (j₂ W₁ W₂ (W₂.inclOut z)) = W₂.inclOut z :=
    fun z => (F₂ W₁ W₂ _).left_inv (struct_out_O₂ z)
  have hS : ∀ z, W₂.inclOut z ∈ hy.codChart.source → j₂ W₁ W₂ (W₂.inclOut z) ∈
      ((F₂ W₁ W₂ (W₂.inclOut y)).symm ≫ₕ hy.codChart).source := fun z hz => by
    rw [OpenPartialHomeomorph.trans_source]
    exact ⟨⟨_, struct_out_O₂ z, rfl⟩, by rw [mem_preimage, hO]; exact hz⟩
  refine IsImmersionAtOfComplement.mk_of_charts hy.equiv hy.domChart _ hy.mem_domChart_source
    (hS y hy.mem_codChart_source) hy.domChart_mem_maximalAtlas
    (struct_trans_mem _ (hA₂ _) hy.codChart_mem_maximalAtlas)
    (fun z hz => hS _ (hy.source_subset_preimage_source hz)) ?_
  intro z hz
  rw [← hy.writtenInCharts hz]
  simp only [Function.comp_apply, OpenPartialHomeomorph.extend_coe,
    OpenPartialHomeomorph.coe_trans, hO]

include hA₁ in
/-- in the chart `F₁.symm ≫ chart` the derivative of `j₁` is the identity -/
theorem struct_mfderiv_id₁ {x : W₁.W} (hx : x ∈ O₁ W₁)
    (hch : chartAt (ℍ n) (j₁ W₁ W₂ x) = (F₁ W₁ W₂ x).symm ≫ₕ chartAt (ℍ n) x)
    (v : TangentSpace (𝓑 n) x) : mfderiv (𝓑 n) (𝓑 n) (j₁ W₁ W₂) x v = v := by
  have hmd := (struct_ld₁ hA₁ hx).mdifferentiableAt (by simp)
  have heq : writtenInExtChartAt (𝓑 n) (𝓑 n) x (j₁ W₁ W₂)
      =ᶠ[𝓝[range (𝓑 n)] (extChartAt (𝓑 n) x x)] id := by
    filter_upwards [extChartAt_target_mem_nhdsWithin x, mem_nhdsWithin_of_mem_nhds
      (extChartAt_preimage_mem_nhds ((isOpen_O₁ W₁).mem_nhds hx))] with z hz hz'
    have e1 : (F₁ W₁ W₂ x).symm (j₁ W₁ W₂ ((extChartAt (𝓑 n) x).symm z)) =
        (extChartAt (𝓑 n) x).symm z := (F₁ W₁ W₂ x).left_inv hz'
    show (𝓑 n) (chartAt (ℍ n) (j₁ W₁ W₂ x) (j₁ W₁ W₂ ((extChartAt (𝓑 n) x).symm z))) = z
    rw [hch, OpenPartialHomeomorph.coe_trans, Function.comp_apply, e1]
    exact (extChartAt (𝓑 n) x).right_inv hz
  have hr : extChartAt (𝓑 n) x x ∈ range (𝓑 n) :=
    extChartAt_target_subset_range x (mem_extChartAt_target x)
  have hh : HasMFDerivAt (𝓑 n) (𝓑 n) (j₁ W₁ W₂) x
      (ContinuousLinearMap.id ℝ (TangentSpace (𝓑 n) x)) :=
    ⟨hmd.continuousAt, (hasFDerivWithinAt_id _ _).congr_of_eventuallyEq heq
      (heq.eq_of_nhdsWithin hr)⟩
  rw [hh.mfderiv]
  rfl

include hA₂ in
/-- in the chart `F₂.symm ≫ chart` the derivative of `j₂` is the identity -/
theorem struct_mfderiv_id₂ {x : W₂.W} (hx : x ∈ O₂ W₂)
    (hch : chartAt (ℍ n) (j₂ W₁ W₂ x) = (F₂ W₁ W₂ x).symm ≫ₕ chartAt (ℍ n) x)
    (v : TangentSpace (𝓑 n) x) : mfderiv (𝓑 n) (𝓑 n) (j₂ W₁ W₂) x v = v := by
  have hmd := (struct_ld₂ hA₂ hx).mdifferentiableAt (by simp)
  have heq : writtenInExtChartAt (𝓑 n) (𝓑 n) x (j₂ W₁ W₂)
      =ᶠ[𝓝[range (𝓑 n)] (extChartAt (𝓑 n) x x)] id := by
    filter_upwards [extChartAt_target_mem_nhdsWithin x, mem_nhdsWithin_of_mem_nhds
      (extChartAt_preimage_mem_nhds ((isOpen_O₂ W₂).mem_nhds hx))] with z hz hz'
    have e1 : (F₂ W₁ W₂ x).symm (j₂ W₁ W₂ ((extChartAt (𝓑 n) x).symm z)) =
        (extChartAt (𝓑 n) x).symm z := (F₂ W₁ W₂ x).left_inv hz'
    show (𝓑 n) (chartAt (ℍ n) (j₂ W₁ W₂ x) (j₂ W₁ W₂ ((extChartAt (𝓑 n) x).symm z))) = z
    rw [hch, OpenPartialHomeomorph.coe_trans, Function.comp_apply, e1]
    exact (extChartAt (𝓑 n) x).right_inv hz
  have hr : extChartAt (𝓑 n) x x ∈ range (𝓑 n) :=
    extChartAt_target_subset_range x (mem_extChartAt_target x)
  have hh : HasMFDerivAt (𝓑 n) (𝓑 n) (j₂ W₁ W₂) x
      (ContinuousLinearMap.id ℝ (TangentSpace (𝓑 n) x)) :=
    ⟨hmd.continuousAt, (hasFDerivWithinAt_id _ _).congr_of_eventuallyEq heq
      (heq.eq_of_nhdsWithin hr)⟩
  rw [hh.mfderiv]
  rfl

include hA₁ in
theorem struct_bo_in (o : TangentOrientation (𝓑 n) (Glue W₁ W₂) (n + 1))
    (ho : W₁.orientation.IsPreservedBy o (j₁ W₁ W₂))
    (hch : ∀ y, chartAt (ℍ n) (j₁ W₁ W₂ (W₁.inclIn y)) =
      (F₁ W₁ W₂ (W₁.inclIn y)).symm ≫ₕ chartAt (ℍ n) (W₁.inclIn y)) :
    o.IsBoundaryOrientation (j₁ W₁ W₂ ∘ W₁.inclIn) fun y => -Y₀.orientation.toFun y := by
  intro y c e hc hneg
  have hid := struct_mfderiv_id₁ hA₁ (struct_in_O₁ y) (hch y)
  have hmd : MDifferentiableAt (𝓡 n) (𝓑 n) W₁.inclIn y :=
    (W₁.isSmoothEmbedding_inclIn.contMDiff y).mdifferentiableAt (by simp)
  have hc' : ∀ i, c i.castSucc = mfderiv (𝓡 n) (𝓑 n) W₁.inclIn y (e i) := by
    intro i
    rw [hc i, mfderiv_comp y ((struct_ld₁ hA₁ (struct_in_O₁ y)).mdifferentiableAt (by simp)) hmd]
    exact hid _
  have h1 := W₁.isBoundaryOrientation_in y c e hc' hneg
  have h2 := ho (W₁.inclIn y) c c fun i => (hid (c i)).symm
  exact h2.symm.trans h1

include hA₂ in
theorem struct_bo_out (o : TangentOrientation (𝓑 n) (Glue W₁ W₂) (n + 1))
    (ho : W₂.orientation.IsPreservedBy o (j₂ W₁ W₂))
    (hch : ∀ y, chartAt (ℍ n) (j₂ W₁ W₂ (W₂.inclOut y)) =
      (F₂ W₁ W₂ (W₂.inclOut y)).symm ≫ₕ chartAt (ℍ n) (W₂.inclOut y)) :
    o.IsBoundaryOrientation (j₂ W₁ W₂ ∘ W₂.inclOut) Y₂.orientation.toFun := by
  intro y c e hc hneg
  have hid := struct_mfderiv_id₂ hA₂ (struct_out_O₂ y) (hch y)
  have hmd : MDifferentiableAt (𝓡 n) (𝓑 n) W₂.inclOut y :=
    (W₂.isSmoothEmbedding_inclOut.contMDiff y).mdifferentiableAt (by simp)
  have hc' : ∀ i, c i.castSucc = mfderiv (𝓡 n) (𝓑 n) W₂.inclOut y (e i) := by
    intro i
    rw [hc i, mfderiv_comp y ((struct_ld₂ hA₂ (struct_out_O₂ y)).mdifferentiableAt (by simp)) hmd]
    exact hid _
  have h1 := W₂.isBoundaryOrientation_out y c e hc' hneg
  have h2 := ho (W₂.inclOut y) c c fun i => (hid (c i)).symm
  exact h2.symm.trans h1

/-- the glued cobordism -/
def struct_cob (o : TangentOrientation (𝓑 n) (Glue W₁ W₂) (n + 1))
    (ho₁ : W₁.orientation.IsPreservedBy o (j₁ W₁ W₂))
    (ho₂ : W₂.orientation.IsPreservedBy o (j₂ W₁ W₂))
    (hch₁ : ∀ y, chartAt (ℍ n) (j₁ W₁ W₂ (W₁.inclIn y)) =
      (F₁ W₁ W₂ (W₁.inclIn y)).symm ≫ₕ chartAt (ℍ n) (W₁.inclIn y))
    (hch₂ : ∀ y, chartAt (ℍ n) (j₂ W₁ W₂ (W₂.inclOut y)) =
      (F₂ W₁ W₂ (W₂.inclOut y)).symm ≫ₕ chartAt (ℍ n) (W₂.inclOut y)) : Cobordism Y₀ Y₂ where
  W := Glue W₁ W₂
  orientation := o
  inclIn := j₁ W₁ W₂ ∘ W₁.inclIn
  inclOut := j₂ W₁ W₂ ∘ W₂.inclOut
  isSmoothEmbedding_inclIn := struct_emb₁ hA₁
  isSmoothEmbedding_inclOut := struct_emb₂ hA₂
  disjoint_range := by
    rw [Set.disjoint_left]
    rintro _ ⟨y, rfl⟩ ⟨y', h⟩
    obtain ⟨z, h1, -⟩ := (j₁_eq_j₂ W₁ W₂).1 h.symm
    exact Set.disjoint_left.1 W₁.disjoint_range ⟨y, rfl⟩ ⟨z, h1.symm⟩
  range_union := (struct_boundary h₁ h₂ hA₁ hA₂ hA₃).symm
  isBoundaryOrientation_in := struct_bo_in hA₁ o ho₁ hch₁
  isBoundaryOrientation_out := struct_bo_out hA₂ o ho₂ hch₂

theorem struct_isGluing (o : TangentOrientation (𝓑 n) (Glue W₁ W₂) (n + 1))
    (ho₁ : W₁.orientation.IsPreservedBy o (j₁ W₁ W₂))
    (ho₂ : W₂.orientation.IsPreservedBy o (j₂ W₁ W₂))
    (hch₁ : ∀ y, chartAt (ℍ n) (j₁ W₁ W₂ (W₁.inclIn y)) =
      (F₁ W₁ W₂ (W₁.inclIn y)).symm ≫ₕ chartAt (ℍ n) (W₁.inclIn y))
    (hch₂ : ∀ y, chartAt (ℍ n) (j₂ W₁ W₂ (W₂.inclOut y)) =
      (F₂ W₁ W₂ (W₂.inclOut y)).symm ≫ₕ chartAt (ℍ n) (W₂.inclOut y)) :
    W₁.IsGluing W₂ (struct_cob h₁ h₂ hA₁ hA₂ hA₃ o ho₁ ho₂ hch₁ hch₂) :=
  ⟨j₁ W₁ W₂, j₂ W₁ W₂, struct_contMDiff_j₁ h₁ h₂ hA₁ hA₃, isClosedEmbedding_j₁ W₁ W₂,
    struct_inj_j₁ h₁ h₂ hA₁ hA₃, struct_contMDiff_j₂ h₁ h₂ hA₂ hA₃, isClosedEmbedding_j₂ W₁ W₂,
    struct_inj_j₂ h₁ h₂ hA₂ hA₃, ho₁, ho₂, range_union W₁ W₂, range_inter W₁ W₂, seam W₁ W₂,
    rfl, rfl⟩

end struct_glue

section struct_concrete

variable {n : ℕ} {Y₀ Y₁ Y₂ : ClosedOrientedManifold.{u} n} {W₁ : Cobordism Y₀ Y₁}
  {W₂ : Cobordism Y₁ Y₂}
  {c₁ : PartialDiffeomorph (𝓑 n) (𝓑 n) (Y₁ × EuclideanHalfSpace 1) W₁.W ∞}
  {c₂ : PartialDiffeomorph (𝓑 n) (𝓑 n) (Y₁ × EuclideanHalfSpace 1) W₂.W ∞}
  (h₁ : IsCollar n W₁.inclOut c₁) (h₂ : IsCollar n W₂.inclIn c₂)

theorem struct_chartG₁ {x : W₁.W} (hx : x ∈ O₁ W₁)
    (h3 : j₁ W₁ W₂ x ∉ g₃ (c₁ := c₁) (c₂ := c₂) '' S₃) :
    chartG h₁ h₂ (j₁ W₁ W₂ x) = (F₁ W₁ W₂ x).symm ≫ₕ chartAt (ℍ n) x := by
  have h1 : j₁ W₁ W₂ x ∈ j₁ W₁ W₂ '' O₁ W₁ := ⟨x, hx, rfl⟩
  unfold chartG
  rw [dif_neg h3, dif_pos h1, j₁_injective W₁ W₂ h1.choose_spec.2]

theorem struct_chartG₂ {x : W₂.W} (hx : x ∈ O₂ W₂)
    (h3 : j₂ W₁ W₂ x ∉ g₃ (c₁ := c₁) (c₂ := c₂) '' S₃) :
    chartG h₁ h₂ (j₂ W₁ W₂ x) = (F₂ W₁ W₂ x).symm ≫ₕ chartAt (ℍ n) x := by
  have h1' : j₂ W₁ W₂ x ∉ j₁ W₁ W₂ '' O₁ W₁ := by
    rintro ⟨z, -, h⟩
    obtain ⟨y, -, rfl⟩ := (j₁_eq_j₂ W₁ W₂).1 h
    exact hx ⟨y, rfl⟩
  unfold chartG
  rw [dif_neg h3, dif_neg h1', j₂_injective W₁ W₂ (cover₂ h₁ h₂ h3 h1').choose_spec.2]

/-- the glued space of two collars: `j₁`, `j₂` are smooth with injective derivative, the
boundary is the two outer ends, and the outer ends are smooth embeddings -/
theorem struct_structure : letI := chartedSpace h₁ h₂; haveI := isManifold h₁ h₂;
    ContMDiff (𝓑 n) (𝓑 n) ∞ (j₁ W₁ W₂) ∧
    (∀ x, Function.Injective (mfderiv (𝓑 n) (𝓑 n) (j₁ W₁ W₂) x)) ∧
    ContMDiff (𝓑 n) (𝓑 n) ∞ (j₂ W₁ W₂) ∧
    (∀ x, Function.Injective (mfderiv (𝓑 n) (𝓑 n) (j₂ W₁ W₂) x)) ∧
    (𝓑 n).boundary (Glue W₁ W₂) =
      range (j₁ W₁ W₂ ∘ W₁.inclIn) ∪ range (j₂ W₁ W₂ ∘ W₂.inclOut) ∧
    IsSmoothEmbedding (𝓡 n) (𝓑 n) ∞ (j₁ W₁ W₂ ∘ W₁.inclIn) ∧
    IsSmoothEmbedding (𝓡 n) (𝓑 n) ∞ (j₂ W₁ W₂ ∘ W₂.inclOut) := by
  let := chartedSpace h₁ h₂
  have := isManifold h₁ h₂
  have hA₁ : ∀ a x : W₁.W, (F₁ W₁ W₂ a).symm ≫ₕ chartAt (ℍ n) x ∈
      IsManifold.maximalAtlas (𝓑 n) ∞ (Glue W₁ W₂) := mem_maxAtlas₁ h₁ h₂
  have hA₂ : ∀ a x : W₂.W, (F₂ W₁ W₂ a).symm ≫ₕ chartAt (ℍ n) x ∈
      IsManifold.maximalAtlas (𝓑 n) ∞ (Glue W₁ W₂) := mem_maxAtlas₂ h₁ h₂
  have hA₃ : ∀ a x : Y₁ × EuclideanHalfSpace 1, (F₃ h₁ h₂ a).symm ≫ₕ chartAt (ℍ n) x ∈
      IsManifold.maximalAtlas (𝓑 n) ∞ (Glue W₁ W₂) := mem_maxAtlas₃ h₁ h₂
  exact ⟨struct_contMDiff_j₁ h₁ h₂ hA₁ hA₃, struct_inj_j₁ h₁ h₂ hA₁ hA₃,
    struct_contMDiff_j₂ h₁ h₂ hA₂ hA₃, struct_inj_j₂ h₁ h₂ hA₂ hA₃,
    struct_boundary h₁ h₂ hA₁ hA₂ hA₃, struct_emb₁ hA₁, struct_emb₂ hA₂⟩

/-- the glued space of two collars with an orientation that the two pieces preserve is a
cobordism, and it is a gluing of the two pieces -/
theorem struct_glue : letI := chartedSpace h₁ h₂; haveI := isManifold h₁ h₂;
    ∀ o : TangentOrientation (𝓑 n) (Glue W₁ W₂) (n + 1),
      W₁.orientation.IsPreservedBy o (j₁ W₁ W₂) → W₂.orientation.IsPreservedBy o (j₂ W₁ W₂) →
      ∃ W : Cobordism Y₀ Y₂, W.W = Glue W₁ W₂ ∧ W.orientation ≍ o ∧ W₁.IsGluing W₂ W := by
  let := chartedSpace h₁ h₂
  have := isManifold h₁ h₂
  intro o ho₁ ho₂
  have hA₁ : ∀ a x : W₁.W, (F₁ W₁ W₂ a).symm ≫ₕ chartAt (ℍ n) x ∈
      IsManifold.maximalAtlas (𝓑 n) ∞ (Glue W₁ W₂) := mem_maxAtlas₁ h₁ h₂
  have hA₂ : ∀ a x : W₂.W, (F₂ W₁ W₂ a).symm ≫ₕ chartAt (ℍ n) x ∈
      IsManifold.maximalAtlas (𝓑 n) ∞ (Glue W₁ W₂) := mem_maxAtlas₂ h₁ h₂
  have hA₃ : ∀ a x : Y₁ × EuclideanHalfSpace 1, (F₃ h₁ h₂ a).symm ≫ₕ chartAt (ℍ n) x ∈
      IsManifold.maximalAtlas (𝓑 n) ∞ (Glue W₁ W₂) := mem_maxAtlas₃ h₁ h₂
  have hch₁ : ∀ y, chartAt (ℍ n) (j₁ W₁ W₂ (W₁.inclIn y)) =
      (F₁ W₁ W₂ (W₁.inclIn y)).symm ≫ₕ chartAt (ℍ n) (W₁.inclIn y) := by
    intro y
    refine struct_chartG₁ h₁ h₂ (struct_in_O₁ y) ?_
    rintro ⟨q, hq, h⟩
    apply struct_not_bd₃ h₁ h₂ hA₃ hq
    rw [h, struct_boundary h₁ h₂ hA₁ hA₂ hA₃]
    exact Or.inl ⟨y, rfl⟩
  have hch₂ : ∀ y, chartAt (ℍ n) (j₂ W₁ W₂ (W₂.inclOut y)) =
      (F₂ W₁ W₂ (W₂.inclOut y)).symm ≫ₕ chartAt (ℍ n) (W₂.inclOut y) := by
    intro y
    refine struct_chartG₂ h₁ h₂ (struct_out_O₂ y) ?_
    rintro ⟨q, hq, h⟩
    apply struct_not_bd₃ h₁ h₂ hA₃ hq
    rw [h, struct_boundary h₁ h₂ hA₁ hA₂ hA₃]
    exact Or.inr ⟨y, rfl⟩
  exact ⟨struct_cob h₁ h₂ hA₁ hA₂ hA₃ o ho₁ ho₂ hch₁ hch₂, rfl, HEq.rfl,
    struct_isGluing h₁ h₂ hA₁ hA₂ hA₃ o ho₁ ho₂ hch₁ hch₂⟩

end struct_concrete

end Gluing

/-- the two collars of a nonempty seam -/
theorem struct_collars {n : ℕ} (hC : Collar1.{u} n) {Y₀ Y₁ Y₂ : ClosedOrientedManifold.{u} n}
    (W₁ : Cobordism Y₀ Y₁) (W₂ : Cobordism Y₁ Y₂) (hY : Nonempty Y₁) :
    (∃ c₁, IsCollar n W₁.inclOut c₁) ∧ ∃ c₂, IsCollar n W₂.inclIn c₂ := by
  obtain ⟨c₁, h₁, -⟩ := (hC _ _ W₁ univ isOpen_univ).2 hY (subset_univ _)
  obtain ⟨c₂, h₂, -⟩ := (hC _ _ W₂ univ isOpen_univ).1 hY (subset_univ _)
  exact ⟨⟨c₁, h₁⟩, c₂, h₂⟩

/-- In any chart, the inward coordinate is `≥ 0`, and `> 0` exactly at interior points. -/
lemma seam_inward_coord {W : Type*} [TopologicalSpace W] [ChartedSpace (ℍ n) W]
    [IsManifold (𝓑 n) ∞ W] (x z : W) (hz : z ∈ (chartAt (ℍ n) x).source) :
    0 ≤ (extChartAt (𝓑 n) x z).2 0 ∧
      (z ∈ (𝓑 n).interior W ↔ 0 < (extChartAt (𝓑 n) x z).2 0) := by
  have hr : extChartAt (𝓑 n) x z ∈ range (𝓑 n) :=
    extChartAt_target_subset_range x ((extChartAt (𝓑 n) x).map_source (by simpa using hz))
  rw [ModelWithCorners.range_prod, range_modelWithCornersEuclideanHalfSpace] at hr
  refine ⟨hr.2, ?_⟩
  have hi : interior (range (𝓑 n)) = univ ×ˢ {v : EuclideanSpace ℝ (Fin 1) | 0 < v 0} := by
    have h1 : interior {y : EuclideanSpace ℝ (Fin 1) | 0 ≤ y 0} = {y | 0 < y 0} := by
      rw [← range_modelWithCornersEuclideanHalfSpace]
      exact interior_range_modelWithCornersEuclideanHalfSpace 1
    rw [ModelWithCorners.range_prod, interior_prod_eq,
      ModelWithCorners.Boundaryless.range_eq_univ (I := 𝓡 n), interior_univ,
      range_modelWithCornersEuclideanHalfSpace, h1]
  have := (𝓑 n).mem_interior_range_iff_of_mem_atlas (n := ∞) (by simp)
    (chart_mem_atlas (ℍ n) z) (chart_mem_atlas (ℍ n) x) (mem_chart_source (ℍ n) z) hz
  have hx' : (chartAt (ℍ n) x).extend (𝓑 n) z ∈ interior ((chartAt (ℍ n) x).extend (𝓑 n)).target
      ↔ (chartAt (ℍ n) x).extend (𝓑 n) z ∈ interior (range (𝓑 n)) := by
    have hm := ((chartAt (ℍ n) x).extend (𝓑 n)).map_source
      (by rwa [(chartAt (ℍ n) x).extend_source])
    rw [(chartAt (ℍ n) x).extend_target] at hm
    rw [(chartAt (ℍ n) x).extend_target, interior_inter,
      ((chartAt (ℍ n) x).open_target.preimage (𝓑 n).continuous_symm).interior_eq, mem_inter_iff]
    exact and_iff_right hm.1
  rw [ModelWithCorners.interior, mem_ofPred_eq, ModelWithCorners.isInteriorPoint_iff]
  show (chartAt (ℍ n) z).extend (𝓑 n) z ∈ interior ((chartAt (ℍ n) z).extend (𝓑 n)).target ↔ _
  rw [this, hx', hi]
  simp [extChartAt]

/-- Membership in the model half-space is nonnegativity of the last coordinate. -/
lemma seam_mem_range (q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin 1)) :
    q ∈ range (𝓑 n) ↔ 0 ≤ q.2 0 := by
  rw [ModelWithCorners.range_prod, ModelWithCorners.Boundaryless.range_eq_univ (I := 𝓡 n),
    range_modelWithCornersEuclideanHalfSpace]
  simp

/-- A derivative of a function `f ≥ 0` vanishing at `x` is positive on the inward normal of the
chart at `x`, if it is nonzero. -/
lemma seam_deriv_pos {W : Type*} [TopologicalSpace W] [ChartedSpace (ℍ n) W]
    [IsManifold (𝓑 n) ∞ W] {f : W → ℝ} {x : W}
    {L : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin 1)) →L[ℝ] ℝ}
    (hf : HasMFDerivAt (𝓑 n) 𝓘(ℝ) f x L) (h0 : f x = 0) (hnn : ∀ᶠ z in 𝓝 x, 0 ≤ f z)
    (hL : L ≠ 0) :
    0 < L ((0 : EuclideanSpace ℝ (Fin n)), EuclideanSpace.single 0 1) := by
  set p := extChartAt (𝓑 n) x x
  have hmin : IsLocalMinOn (writtenInExtChartAt (𝓑 n) 𝓘(ℝ) x f) (range (𝓑 n)) p := by
    rw [← map_extChartAt_symm_nhdsWithin_range (I := 𝓑 n) x] at hnn
    filter_upwards [hnn] with q hq
    simp only [writtenInExtChartAt, extChartAt_model_space_eq_id, PartialEquiv.refl_coe,
      Function.comp_apply, id, p, extChartAt_to_inv, h0]
    exact hq
  have hp : 0 ≤ p.2 0 := (seam_mem_range n p).1 (extChartAt_target_subset_range x
    (mem_extChartAt_target x))
  have hconv : Convex ℝ (range (𝓑 n)) := by
    intro a ha b hb s t hs ht hst
    rw [seam_mem_range] at ha hb ⊢
    simp only [Prod.snd_add, Prod.smul_snd, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    positivity
  have key : ∀ w : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin 1),
      0 ≤ p.2 0 + w.2 0 → 0 ≤ L w := by
    intro w hw
    refine hmin.hasFDerivWithinAt_nonneg hf.2 (mem_posTangentConeAt_of_segment_subset
      (hconv.segment_subset ((seam_mem_range n p).2 hp) ?_))
    rw [seam_mem_range]
    simpa using hw
  have hu : ∀ u : EuclideanSpace ℝ (Fin n), L (u, 0) = 0 := by
    intro u
    have h1 := key (u, 0) (by simpa using hp)
    have h2 := key (-u, 0) (by simpa using hp)
    have h3 : L (-u, 0) = - L (u, 0) := by
      rw [← map_neg]; congr 1; simp
    linarith
  have hv := key ((0 : EuclideanSpace ℝ (Fin n)), EuclideanSpace.single 0 1)
    (by simp; linarith)
  refine lt_of_le_of_ne hv fun h => hL (ContinuousLinearMap.ext fun w => ?_)
  have hw : w = (w.1, 0) +
      (w.2 0) • ((0 : EuclideanSpace ℝ (Fin n)), EuclideanSpace.single 0 1) := by
    refine Prod.ext (by simp) ?_
    ext i
    fin_cases i
    simp
  rw [hw, map_add, map_smul, hu, ← h]
  simp

/-- A collar of a boundary end points inward: its derivative along the half-line has positive
last chart coordinate. -/
theorem seam_inward {W : Type u} [TopologicalSpace W] [ChartedSpace (ℍ n) W]
    [IsManifold (𝓑 n) ∞ W] {Y : ClosedOrientedManifold.{u} n} {ι : Y → W}
    {c : PartialDiffeomorph (𝓑 n) (𝓑 n) (Y × EuclideanHalfSpace 1) W ∞}
    (hc : IsCollar n ι c) (y : Y) (hy : ι y ∈ (𝓑 n).boundary W) :
    0 < (mfderiv (𝓑 n) (𝓑 n) c (y, 0)
      ((0 : EuclideanSpace ℝ (Fin n)), EuclideanSpace.single 0 1)).2 0 := by
  let κ : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin 1)) →L[ℝ] ℝ :=
    (EuclideanSpace.proj (0 : Fin 1) : _ →L[ℝ] ℝ).comp (ContinuousLinearMap.snd ℝ _ _)
  have hmem : (y, (0 : EuclideanHalfSpace 1)) ∈ c.source := hc.1 ▸ mem_univ _
  have hcd : MDifferentiableAt (𝓑 n) (𝓑 n) c (y, 0) :=
    ((c.contMDiffOn_toFun _ hmem).contMDiffAt
      (c.open_source.mem_nhds hmem)).mdifferentiableAt (by simp)
  have hcy : c (y, 0) = ι y := hc.2 y
  have hed : HasMFDerivAt (𝓑 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin 1))
      (extChartAt (𝓑 n) (ι y)) (c (y, 0)) (ContinuousLinearMap.id ℝ _) := by
    rw [hcy, ← mfderiv_extChartAt_self]
    exact (mdifferentiableAt_extChartAt (mem_chart_source _ _)).hasMFDerivAt
  have hf := (κ.hasMFDerivAt (x := extChartAt (𝓑 n) (ι y) (c (y, 0)))).comp (y, 0)
    (hed.comp (y, 0) hcd.hasMFDerivAt)
  have key := seam_deriv_pos n hf ?_ ?_ ?_
  · exact key
  · have h := seam_inward_coord n (ι y) (ι y) (mem_chart_source _ _)
    have hni : ι y ∉ (𝓑 n).interior W := fun hi =>
      ((𝓑 n).isInteriorPoint_iff_not_isBoundaryPoint (ι y)).1 hi hy
    rw [h.2] at hni
    show (extChartAt (𝓑 n) (ι y) (c (y, 0))).2 0 = 0
    rw [hcy]
    linarith [not_lt.1 hni, h.1]
  · have hcont : ContinuousAt c (y, 0) := hcd.continuousAt
    have hs : (chartAt (ℍ n) (ι y)).source ∈ 𝓝 (c (y, 0)) := by
      rw [hcy]; exact (chartAt (ℍ n) (ι y)).open_source.mem_nhds (mem_chart_source _ (ι y))
    filter_upwards [hcont.preimage_mem_nhds hs] with p hp
    exact (seam_inward_coord n (ι y) (c p) hp).1
  · intro h0
    obtain ⟨w, hw⟩ := (IsLocalDiffeomorphAt.mfderivToContinuousLinearEquiv
      (c.isLocalDiffeomorphAt (I := 𝓑 n) (J := 𝓑 n) (hx := hmem)) (by simp)).surjective
      ((0 : EuclideanSpace ℝ (Fin n)), EuclideanSpace.single 0 1)
    have h1 := congrArg (fun L : _ →L[ℝ] ℝ => L w) h0
    have h2 : κ (mfderiv (𝓑 n) (𝓑 n) c (y, 0) w) = 0 := h1
    erw [hw] at h2
    simp [κ] at h2

/-- Along the end, the derivative of a collar is the derivative of the end. -/
theorem seam_collar_deriv {W : Type u} [TopologicalSpace W] [ChartedSpace (ℍ n) W]
    [IsManifold (𝓑 n) ∞ W] {Y : ClosedOrientedManifold.{u} n} {ι : Y → W}
    {c : PartialDiffeomorph (𝓑 n) (𝓑 n) (Y × EuclideanHalfSpace 1) W ∞}
    (hc : IsCollar n ι c) (y : Y) (u : EuclideanSpace ℝ (Fin n)) :
    mfderiv (𝓑 n) (𝓑 n) c (y, 0) (u, 0) = mfderiv (𝓡 n) (𝓑 n) ι y u := by
  have hmem : (y, (0 : EuclideanHalfSpace 1)) ∈ c.source := hc.1 ▸ mem_univ _
  have hcd : MDifferentiableAt (𝓑 n) (𝓑 n) c (y, 0) :=
    ((c.contMDiffOn_toFun _ hmem).contMDiffAt
      (c.open_source.mem_nhds hmem)).mdifferentiableAt (by simp)
  have hι : ι = c ∘ fun y => (y, (0 : EuclideanHalfSpace 1)) := funext fun y => (hc.2 y).symm
  have hi : HasMFDerivAt (𝓡 n) (𝓑 n) (fun y : Y => (y, (0 : EuclideanHalfSpace 1))) y
      ((ContinuousLinearMap.id ℝ _).prod 0) :=
    (hasMFDerivAt_id y).prodMk (hasMFDerivAt_const _ _)
  have h := hcd.hasMFDerivAt.comp y hi
  rw [← hι] at h
  rw [h.mfderiv]
  rfl

/-- the chain rule for a smooth map after a collar -/
theorem seam_comp_collar {W X : Type u} [TopologicalSpace W] [ChartedSpace (ℍ n) W]
    [IsManifold (𝓑 n) ∞ W] [TopologicalSpace X] [ChartedSpace (ℍ n) X]
    {Y : ClosedOrientedManifold.{u} n} {ι : Y → W}
    {c : PartialDiffeomorph (𝓑 n) (𝓑 n) (Y × EuclideanHalfSpace 1) W ∞}
    (hc : IsCollar n ι c) {j : W → X} (hj : ContMDiff (𝓑 n) (𝓑 n) ∞ j) (y : Y)
    (v : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin 1)) :
    mfderiv (𝓑 n) (𝓑 n) (j ∘ c) (y, 0) v =
      mfderiv (𝓑 n) (𝓑 n) j (c (y, 0)) (mfderiv (𝓑 n) (𝓑 n) c (y, 0) v) := by
  have hmem : (y, (0 : EuclideanHalfSpace 1)) ∈ c.source := hc.1 ▸ mem_univ _
  have hcd : MDifferentiableAt (𝓑 n) (𝓑 n) c (y, 0) :=
    ((c.contMDiffOn_toFun _ hmem).contMDiffAt
      (c.open_source.mem_nhds hmem)).mdifferentiableAt (by simp)
  rw [mfderiv_comp (y, 0) ((hj _).mdifferentiableAt (by simp)) hcd]
  rfl

namespace Gluing

/-- `s ↦ expH (σ s)` is smooth on the half-line -/
theorem seam_cmd_exp (σ : ℝ) :
    ContMDiff (𝓡∂ 1) (𝓡∂ 1) ∞ fun s : EuclideanHalfSpace 1 => expH (σ * s.1 0) := by
  rw [← contMDiffOn_univ]
  refine cmd_ehs ?_
  refine cmd_of_contDiffOn
    (φ := fun v => EuclideanSpace.single (0 : Fin 1) (Real.exp (σ * v 0)))
    (t := {v | v 0 ∈ univ}) ?_ fun _ _ => trivial
  exact contDiff_single_comp (ψ := fun r => Real.exp (σ * r)) (t := univ)
    (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)).contDiffOn

/-- the derivative of `s ↦ expH (σ s)` at the origin of the half-line -/
theorem seam_mfderiv_exp (σ : ℝ) (w : EuclideanSpace ℝ (Fin 1)) :
    mfderiv (𝓡∂ 1) (𝓡∂ 1) (fun s : EuclideanHalfSpace 1 => expH (σ * s.1 0)) 0 w = σ • w := by
  have hd := (seam_cmd_exp σ 0).mdifferentiableAt (by simp)
  let e0 : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  let g : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
    fun v => Real.exp (σ * v 0) • e0
  have hg : HasFDerivAt g (((σ • (EuclideanSpace.proj (0 : Fin 1) : _ →L[ℝ] ℝ))).smulRight e0)
      (0 : EuclideanSpace ℝ (Fin 1)) := by
    have h1 : HasFDerivAt (fun v : EuclideanSpace ℝ (Fin 1) => σ * v 0)
        (σ • (EuclideanSpace.proj (0 : Fin 1) : _ →L[ℝ] ℝ)) 0 := by
      simpa using ((EuclideanSpace.proj (0 : Fin 1) : _ →L[ℝ] ℝ).hasFDerivAt (x := 0)).const_mul σ
    have h2 := ((Real.hasDerivAt_exp _).comp_hasFDerivAt _ h1).smul_const e0
    simpa using h2
  have heq : EqOn (writtenInExtChartAt (𝓡∂ 1) (𝓡∂ 1) 0
      (fun s : EuclideanHalfSpace 1 => expH (σ * s.1 0))) g (range (𝓡∂ 1)) := by
    rintro v ⟨s, rfl⟩
    ext i; fin_cases i
    simp [writtenInExtChartAt, g, e0, expH, modelWithCornersEuclideanHalfSpace, chartAt_self_eq,
      max_eq_left s.2]
  have hmem : (extChartAt (𝓡∂ 1) (0 : EuclideanHalfSpace 1)) 0 ∈ range (𝓡∂ 1) :=
    extChartAt_target_subset_range _ (mem_extChartAt_target _)
  have h0 : (extChartAt (𝓡∂ 1) (0 : EuclideanHalfSpace 1)) 0 = 0 := by
    ext i; fin_cases i; simp [chartAt_self_eq, modelWithCornersEuclideanHalfSpace]; rfl
  simp only [mfderiv, hd]
  rw [fderivWithin_congr heq (heq hmem)]
  rw [h0] at hmem ⊢
  rw [hg.hasFDerivWithinAt.fderivWithin ((𝓡∂ 1).uniqueDiffOn _ hmem)]
  show ((σ • (EuclideanSpace.proj (0 : Fin 1) : _ →L[ℝ] ℝ)).smulRight e0) w = σ • w
  ext i; fin_cases i
  simp [e0]

section seam_seam

variable {n : ℕ} {Y₀ Y₁ Y₂ : ClosedOrientedManifold.{u} n} {W₁ : Cobordism Y₀ Y₁}
  {W₂ : Cobordism Y₁ Y₂}
  {c₁ : PartialDiffeomorph (𝓑 n) (𝓑 n) (Y₁ × EuclideanHalfSpace 1) W₁.W ∞}
  {c₂ : PartialDiffeomorph (𝓑 n) (𝓑 n) (Y₁ × EuclideanHalfSpace 1) W₂.W ∞}
  (h₁ : IsCollar n W₁.inclOut c₁) (h₂ : IsCollar n W₂.inclIn c₂)
  [ChartedSpace (ℍ n) (Glue W₁ W₂)] [IsManifold (𝓑 n) ∞ (Glue W₁ W₂)]
  (hA₃ : ∀ a x : Y₁ × EuclideanHalfSpace 1, (F₃ h₁ h₂ a).symm ≫ₕ chartAt (ℍ n) x ∈
    IsManifold.maximalAtlas (𝓑 n) ∞ (Glue W₁ W₂))

/-- the derivative of the seam coordinate change `struct_ψ₁` or `struct_ψ₂` at the seam -/
theorem seam_dψ (σ : ℝ) (y : Y₁) (v : orient_T n) :
    mfderiv (𝓑 n) (𝓑 n) (Prod.map (id : Y₁ → Y₁)
      fun s : EuclideanHalfSpace 1 => expH (σ * s.1 0)) (y, 0) v = (v.1, σ • v.2) := by
  have hd := (seam_cmd_exp σ 0).mdifferentiableAt (by simp)
  rw [mfderiv_prodMap mdifferentiableAt_id hd, mfderiv_id]
  show (v.1, mfderiv (𝓡∂ 1) (𝓡∂ 1) (fun s : EuclideanHalfSpace 1 => expH (σ * s.1 0)) 0 v.2) = _
  rw [seam_mfderiv_exp]
  rfl

include hA₃ in
/-- the derivative at the seam of a map factoring through `F₃` and a seam coordinate change -/
theorem seam_dseam (σ : ℝ) (y : Y₁) (f : Y₁ × EuclideanHalfSpace 1 → Glue W₁ W₂)
    (he : f = F₃ h₁ h₂ (y, expH 0) ∘
      Prod.map (id : Y₁ → Y₁) fun s : EuclideanHalfSpace 1 => expH (σ * s.1 0))
    (v : orient_T n) :
    mfderiv (𝓑 n) (𝓑 n) f (y, 0) v =
      mfderiv (𝓑 n) (𝓑 n) (F₃ h₁ h₂ (y, expH 0)) (y, expH 0) (v.1, σ • v.2) := by
  have hq : Prod.map (id : Y₁ → Y₁) (fun s : EuclideanHalfSpace 1 => expH (σ * s.1 0))
      (y, 0) = (y, expH 0) := by
    simp only [Prod.map_apply, id]
    congr 2
    show σ * 0 = 0
    ring
  have hS : (y, expH 0) ∈ S₃ (Y₁ := Y₁) := by
    show 0 < (expH _).1 0; rw [expH_coord]; exact Real.exp_pos _
  have hF : MDifferentiableAt (𝓑 n) (𝓑 n) (F₃ h₁ h₂ (y, expH 0))
      (Prod.map (id : Y₁ → Y₁) (fun s : EuclideanHalfSpace 1 => expH (σ * s.1 0)) (y, 0)) := by
    rw [hq]; exact (struct_F₃_at h₁ h₂ hA₃ (q := (y, expH 0)) hS).mdifferentiableAt (by simp)
  have hψ : MDifferentiableAt (𝓑 n) (𝓑 n) (Prod.map (id : Y₁ → Y₁)
      fun s : EuclideanHalfSpace 1 => expH (σ * s.1 0)) (y, 0) :=
    ((contMDiff_id.prodMap (seam_cmd_exp σ)) (y, 0)).mdifferentiableAt (by simp)
  rw [he, mfderiv_comp (y, 0) hF hψ]
  erw [ContinuousLinearMap.comp_apply, seam_dψ]
  rw [hq]

omit [ChartedSpace (ℍ n) (Glue W₁ W₂)] [IsManifold (𝓑 n) ∞ (Glue W₁ W₂)] in
include h₁ h₂ in
theorem seam_fac₁ (q : Y₁ × EuclideanHalfSpace 1) : j₁ W₁ W₂ ∘ c₁ = F₃ h₁ h₂ q ∘
    Prod.map (id : Y₁ → Y₁) fun s : EuclideanHalfSpace 1 => expH ((-1) * s.1 0) := by
  funext p
  have hp : p ∈ c₁.source := h₁.1 ▸ mem_univ p
  have h := struct_j₁_eq h₁ h₂ (c₁.map_source hp)
  have e : c₁.symm.toPartialEquiv (c₁.toPartialEquiv p) = p := c₁.toPartialEquiv.left_inv hp
  rw [e] at h
  rw [Function.comp_apply, ← h]
  simp only [Function.comp_apply, F₃_apply, struct_ψ₁, neg_one_mul]

omit [ChartedSpace (ℍ n) (Glue W₁ W₂)] [IsManifold (𝓑 n) ∞ (Glue W₁ W₂)] in
include h₁ h₂ in
theorem seam_fac₂ (q : Y₁ × EuclideanHalfSpace 1) : j₂ W₁ W₂ ∘ c₂ = F₃ h₁ h₂ q ∘
    Prod.map (id : Y₁ → Y₁) fun s : EuclideanHalfSpace 1 => expH (1 * s.1 0) := by
  funext p
  have hp : p ∈ c₂.source := h₂.1 ▸ mem_univ p
  have h := struct_j₂_eq h₁ h₂ (c₂.map_source hp)
  have e : c₂.symm.toPartialEquiv (c₂.toPartialEquiv p) = p := c₂.toPartialEquiv.left_inv hp
  rw [e] at h
  rw [Function.comp_apply, ← h]
  simp only [Function.comp_apply, F₃_apply, struct_ψ₂, one_mul]

include hA₃ in
/-- the two collars have opposite normal derivatives and equal tangential ones at the seam -/
theorem seam_seam_deriv (y : Y₁) (u : EuclideanSpace ℝ (Fin n)) (w : EuclideanSpace ℝ (Fin 1)) :
    mfderiv (𝓑 n) (𝓑 n) (j₁ W₁ W₂ ∘ c₁) (y, 0) (u, w) =
      mfderiv (𝓑 n) (𝓑 n) (j₂ W₁ W₂ ∘ c₂) (y, 0) (u, -w) := by
  rw [seam_dseam h₁ h₂ hA₃ (-1) y _ (seam_fac₁ h₁ h₂ _),
    seam_dseam h₁ h₂ hA₃ 1 y _ (seam_fac₂ h₁ h₂ _)]
  simp only [neg_smul, one_smul]
  rfl

end seam_seam

end Gluing

namespace Gluing

section seamOr_lin

variable {n : ℕ}

/-- the basis `(eᵢ, 0)` followed by `(0, e₀)` of the model tangent space -/
def seamOr_B (n : ℕ) : Module.Basis (Fin (n + 1)) ℝ (orient_T n) :=
  (((EuclideanSpace.basisFun (Fin n) ℝ).toBasis).prod
    (EuclideanSpace.basisFun (Fin 1) ℝ).toBasis).reindex finSumFinEquiv

theorem seamOr_B_castSucc (i : Fin n) :
    seamOr_B n i.castSucc = (EuclideanSpace.single i 1, 0) := by
  simp [seamOr_B, Module.Basis.reindex_apply, finSumFinEquiv_symm_apply_castSucc]

theorem seamOr_B_last : seamOr_B n (Fin.last n) = (0, EuclideanSpace.single 0 1) := by
  simp [seamOr_B, Module.Basis.reindex_apply, finSumFinEquiv_symm_last]

/-- `seamOr_B` with its last vector negated -/
def seamOr_Bn (n : ℕ) : Module.Basis (Fin (n + 1)) ℝ (orient_T n) :=
  (seamOr_B n).unitsSMul (Function.update 1 (Fin.last n) (-1))

theorem seamOr_Bn_castSucc (i : Fin n) : seamOr_Bn n i.castSucc = seamOr_B n i.castSucc := by
  simp [seamOr_Bn, Module.Basis.unitsSMul_apply, Fin.castSucc_ne_last]

theorem seamOr_Bn_last : seamOr_Bn n (Fin.last n) = -seamOr_B n (Fin.last n) := by
  simp [seamOr_Bn, Module.Basis.unitsSMul_apply]

theorem seamOr_Bn_orientation : (seamOr_Bn n).orientation = -(seamOr_B n).orientation :=
  Module.Basis.orientation_neg_single _ _

theorem seamOr_neg_iff {V : Type*} [AddCommGroup V] [Module ℝ V] {k : ℕ}
    (b : Module.Basis (Fin k) ℝ V) (o : Orientation ℝ V (Fin k)) :
    b.orientation = -o ↔ b.orientation ≠ o := by
  have := Module.Finite.of_basis b
  have h := Orientation.eq_or_eq_neg b.orientation o (Module.finrank_eq_card_basis b).symm
  exact ⟨fun h₁ h₂ => Module.Ray.ne_neg_self o (h₂.symm.trans h₁), h.resolve_left⟩

/-- two orientations that agree on whether one basis is positive are equal -/
theorem seamOr_or_eq {V : Type*} [AddCommGroup V] [Module ℝ V] {k : ℕ}
    (b : Module.Basis (Fin k) ℝ V) (o o' : Orientation ℝ V (Fin k))
    (h : b.orientation = o ↔ b.orientation = o') : o = o' := by
  by_cases h1 : b.orientation = o
  · exact h1.symm.trans (h.1 h1)
  · have h2 : b.orientation ≠ o' := fun h2 => h1 (h.2 h2)
    exact neg_inj.1 (((seamOr_neg_iff b o).2 h1).symm.trans ((seamOr_neg_iff b o').2 h2))

theorem seamOr_flip {V : Type*} [AddCommGroup V] [Module ℝ V] {k : ℕ}
    (b b' : Module.Basis (Fin k) ℝ V) (hbb : b'.orientation = -b.orientation)
    (o : Orientation ℝ V (Fin k)) {P : Prop} (h : b'.orientation = o ↔ ¬P) :
    b.orientation = o ↔ P := by
  rw [hbb] at h
  constructor
  · intro h1
    by_contra hP
    have h2 := h.2 hP
    rw [h1] at h2
    exact Module.Ray.ne_neg_self o h2.symm
  · intro hP
    by_contra h1
    have h2 := (seamOr_neg_iff b o).2 h1
    exact h.1 (by rw [h2]; exact neg_neg o) hP

/-- orientations pushed forward along two maps agree if one basis detects both -/
theorem seamOr_agree {V V' : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup V']
    [Module ℝ V'] {k : ℕ} (b₁ b₂ : Module.Basis (Fin k) ℝ V) (L₁ L₂ : V ≃ₗ[ℝ] V')
    (o₁ o₂ : Orientation ℝ V (Fin k)) {P : Prop} (h₁ : b₁.orientation = o₁ ↔ P)
    (h₂ : b₂.orientation = o₂ ↔ P) (hQ : b₁.map L₁ = b₂.map L₂) :
    Orientation.map (Fin k) L₁ o₁ = Orientation.map (Fin k) L₂ o₂ := by
  refine seamOr_or_eq (b₁.map L₁) _ _ ?_
  have e1 : (b₁.map L₁).orientation = Orientation.map _ L₁ o₁ ↔ P := by
    rw [Module.Basis.orientation_map, (Orientation.map _ L₁).injective.eq_iff, h₁]
  have e2 : (b₁.map L₁).orientation = Orientation.map _ L₂ o₂ ↔ P := by
    rw [hQ, Module.Basis.orientation_map, (Orientation.map _ L₂).injective.eq_iff, h₂]
  exact e1.trans e2.symm

end seamOr_lin

section seamOr_collar

variable {n : ℕ}

theorem seamOr_inj_collar {W : Type u} [TopologicalSpace W] [ChartedSpace (ℍ n) W]
    [IsManifold (𝓑 n) ∞ W] {Y : ClosedOrientedManifold.{u} n} {ι : Y → W}
    {c : PartialDiffeomorph (𝓑 n) (𝓑 n) (Y × EuclideanHalfSpace 1) W ∞}
    (hc : IsCollar n ι c) (y : Y) : Function.Injective (mfderiv (𝓑 n) (𝓑 n) c (y, 0)) := by
  have hmem : (y, (0 : EuclideanHalfSpace 1)) ∈ c.source := hc.1 ▸ mem_univ _
  exact fun a b h => (IsLocalDiffeomorphAt.mfderivToContinuousLinearEquiv
      (c.isLocalDiffeomorphAt (I := 𝓑 n) (J := 𝓑 n) (hx := hmem)) (by simp)).injective h

/-- the collar image of `seamOr_Bn` is a boundary basis of the end -/
theorem seamOr_bdry {W : Type u} [TopologicalSpace W] [ChartedSpace (ℍ n) W]
    [IsManifold (𝓑 n) ∞ W] {Y : ClosedOrientedManifold.{u} n} {ι : Y → W}
    {c : PartialDiffeomorph (𝓑 n) (𝓑 n) (Y × EuclideanHalfSpace 1) W ∞}
    (hc : IsCollar n ι c) (o : TangentOrientation (𝓑 n) W (n + 1))
    (σ : ∀ y : Y, Orientation ℝ (TangentSpace (𝓡 n) y) (Fin n))
    (hb : o.IsBoundaryOrientation ι σ) (y : Y) (hy : ι y ∈ (𝓑 n).boundary W) :
    ((seamOr_Bn n).map (orient_L _ (seamOr_inj_collar hc y))).orientation = o.toFun (ι y) ↔
      (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.orientation = σ y := by
  refine hb y _ _ (fun i => ?_) ?_
  · show mfderiv (𝓑 n) (𝓑 n) c (y, 0) (seamOr_Bn n i.castSucc) = _
    have he : (EuclideanSpace.basisFun (Fin n) ℝ).toBasis i = EuclideanSpace.single i 1 := by
      simp
    rw [seamOr_Bn_castSucc, seamOr_B_castSucc, seam_collar_deriv n hc y]
    exact congrArg (mfderiv (𝓡 n) (𝓑 n) ι y) he.symm
  · show WithLp.ofLp (mfderiv (𝓑 n) (𝓑 n) c (y, 0) (seamOr_Bn n (Fin.last n))).2 0 < 0
    rw [seamOr_Bn_last, seamOr_B_last]
    erw [ContinuousLinearMap.map_neg]
    have key : ∀ w : orient_T n, 0 < w.2 0 → (-w).2 0 < 0 := fun w hw => by simpa using hw
    exact key _ (seam_inward n hc y hy)

end seamOr_collar

section seamOr_seam

variable {n : ℕ} {Y₀ Y₁ Y₂ : ClosedOrientedManifold.{u} n} {W₁ : Cobordism Y₀ Y₁}
  {W₂ : Cobordism Y₁ Y₂}
  {c₁ : PartialDiffeomorph (𝓑 n) (𝓑 n) (Y₁ × EuclideanHalfSpace 1) W₁.W ∞}
  {c₂ : PartialDiffeomorph (𝓑 n) (𝓑 n) (Y₁ × EuclideanHalfSpace 1) W₂.W ∞}
  (h₁ : IsCollar n W₁.inclOut c₁) (h₂ : IsCollar n W₂.inclIn c₂)
  [ChartedSpace (ℍ n) (Glue W₁ W₂)] [IsManifold (𝓑 n) ∞ (Glue W₁ W₂)]
  (hA₃ : ∀ a x : Y₁ × EuclideanHalfSpace 1, (F₃ h₁ h₂ a).symm ≫ₕ chartAt (ℍ n) x ∈
    IsManifold.maximalAtlas (𝓑 n) ∞ (Glue W₁ W₂))
  (hj₁ : ContMDiff (𝓑 n) (𝓑 n) ∞ (j₁ W₁ W₂)) (hj₂ : ContMDiff (𝓑 n) (𝓑 n) ∞ (j₂ W₁ W₂))
  (hd₁ : ∀ x, Function.Injective (mfderiv (𝓑 n) (𝓑 n) (j₁ W₁ W₂) x))
  (hd₂ : ∀ x, Function.Injective (mfderiv (𝓑 n) (𝓑 n) (j₂ W₁ W₂) x))

include hA₃ hj₁ hj₂ in
/-- the derivatives of `j₁ ∘ c₁` and `j₂ ∘ c₂` at the seam differ by the normal flip -/
theorem seamOr_key (y : Y₁) (v : orient_T n) :
    orient_L₁ hd₁ (W₁.inclOut y) (orient_L _ (seamOr_inj_collar h₁ y) v) =
      orient_L₂ hd₂ (W₂.inclIn y) (orient_L _ (seamOr_inj_collar h₂ y) (v.1, -v.2)) := by
  have e₁ := seam_comp_collar n h₁ hj₁ y v
  have e₂ := seam_comp_collar n h₂ hj₂ y (v.1, -v.2)
  have e := seam_seam_deriv h₁ h₂ hA₃ y v.1 v.2
  rw [h₁.2 y] at e₁
  rw [h₂.2 y] at e₂
  exact e₁.symm.trans (e.trans e₂)

include hA₃ hj₁ hj₂ in
/-- the two push-forward orientations agree along the seam -/
theorem seamOr_seamAgree : orient_SeamAgree hd₁ hd₂ := by
  intro y
  set e := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  set D₁ := orient_L _ (seamOr_inj_collar h₁ y)
  set D₂ := orient_L _ (seamOr_inj_collar h₂ y)
  set L₁ := orient_L₁ hd₁ (W₁.inclOut y)
  set L₂ := orient_L₂ hd₂ (W₂.inclIn y)
  have k₁ := seamOr_bdry h₁ W₁.orientation _ W₁.isBoundaryOrientation_out y
    (W₁.range_union ▸ Or.inr ⟨y, rfl⟩)
  have k₂ := seamOr_bdry h₂ W₂.orientation _ W₂.isBoundaryOrientation_in y
    (W₂.range_union ▸ Or.inl ⟨y, rfl⟩)
  have hn : ((seamOr_Bn n).map D₂).orientation = -((seamOr_B n).map D₂).orientation := by
    rw [Module.Basis.orientation_map, Module.Basis.orientation_map, seamOr_Bn_orientation]
    exact Orientation.map_neg _ _
  have k₂' := seamOr_flip _ _ hn _ (k₂.trans (seamOr_neg_iff e _))
  have hQ : ((seamOr_Bn n).map D₁).map L₁ = ((seamOr_B n).map D₂).map L₂ := by
    refine Module.Basis.eq_of_apply_eq fun i => ?_
    show L₁ (D₁ (seamOr_Bn n i)) = L₂ (D₂ (seamOr_B n i))
    have hv : ((seamOr_Bn n i).1, -(seamOr_Bn n i).2) = seamOr_B n i := by
      induction i using Fin.lastCases with
      | last => rw [seamOr_Bn_last, seamOr_B_last]; simp
      | cast i => rw [seamOr_Bn_castSucc, seamOr_B_castSucc]; simp
    rw [seamOr_key h₁ h₂ hA₃ hj₁ hj₂ hd₁ hd₂ y, hv]
  exact seamOr_agree _ _ L₁ L₂ _ _ k₁ k₂' hQ

end seamOr_seam

end Gluing

/-- gluing exists, given collars of nonempty ends -/
theorem glueEx : Collar1.{u} n → GlueEx.{u} n := by
  intro hC Y₀ Y₁ Y₂ W₁ W₂
  rcases isEmpty_or_nonempty Y₁ with hY | hY
  · obtain ⟨W, -, hW⟩ := empty_glue hY W₁ W₂
    exact ⟨W, hW⟩
  obtain ⟨⟨c₁, h₁⟩, c₂, h₂⟩ := struct_collars hC W₁ W₂ hY
  let := Gluing.chartedSpace h₁ h₂
  have := Gluing.isManifold h₁ h₂
  obtain ⟨hj₁, hd₁, hj₂, hd₂, -⟩ := Gluing.struct_structure h₁ h₂
  obtain ⟨o, ho₁, ho₂⟩ := Gluing.orient_orientation_seam h₁ h₂ hj₁ hd₁ hj₂ hd₂
    (Gluing.seamOr_seamAgree h₁ h₂ (Gluing.mem_maxAtlas₃ h₁ h₂) hj₁ hj₂ hd₁ hd₂)
  obtain ⟨W, -, -, hW⟩ := Gluing.struct_glue h₁ h₂ o ho₁ ho₂
  exact ⟨W, hW⟩

end BordismConstruction
