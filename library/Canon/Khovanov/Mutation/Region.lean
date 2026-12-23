/-
Wehrli's category of decorated cobordisms over a region of the plane.
-/
import Canon.Lemmas.Khovanov.MarkedRegion.Reparam
import Canon.Lemmas.Khovanov.MarkedRegion.Squeeze
import Mathlib.Algebra.Field.ZMod
import Mathlib.Analysis.Calculus.FDeriv.Equiv
import Mathlib.Analysis.Calculus.TangentCone.Prod
import Mathlib.CategoryTheory.Category.Cat
import Mathlib.CategoryTheory.Linear.Basic

/-!
# Decorated cobordisms over a region of the plane

Let `U` be a closed region of the plane with smooth boundary, for instance a disc, an annulus, a
half-plane or the plane itself, and let `P` be a finite set of points of its boundary.  The objects
of Wehrli's category are the compact curves in `U` that are properly embedded with boundary `P`.  A
decorated cobordism between two of them is a compact surface in `U × [0, 1]` with finitely many
dots.  A morphism is a linear combination over `𝔽₂` of isotopy classes of decorated cobordisms,
modulo three relations that hold in every small ball:

* a surface with a split sphere without dots is zero,
* a split sphere with exactly one dot may be left out,
* a neck may be cut: a surface is the sum of the two surfaces in which a tube without dots is
  replaced by two discs, one of the two discs carrying a dot.

Morphisms are composed by stacking.

## Main definitions

* `Supplements.MarkedRegion`: the pairs `(U, P)`.
* `Supplements.MarkedRegion.Curve`, `Supplements.MarkedRegion.DecoratedCobordism`: the curves
  and the decorated cobordisms between them.
* `Supplements.MarkedRegion.relations`: isotopy and the three local relations.
* `Supplements.MarkedRegion.CobEll R`: the category.

## Implementation notes

The surfaces are products with an interval near the bottom and near the top, so that a stack is a
smooth surface.  The isotopies move the points of the side wall vertically, because the isotopies
that give the unit laws and the associativity of stacking do so.
-/

open Set Filter CategoryTheory BarNatan.EmbeddedCob3
open FurtherNotions.AnnularCobordism (sphere neck caps)
open scoped ContDiff Topology unitInterval

noncomputable section

namespace Supplements

/-- The **regions with marked points**: the closed regions `U` of the plane with smooth boundary,
each with a finite set `P` of marked points on its boundary.  Those with connected inside are the
closures of the domains of the plane with smooth boundary
(`Supplements.MarkedRegion.exists_isConnected_interior_iff`). The curves and surfaces of Wehrli's
categories lie in `U` and over `U`, and the curves end at the points of `P`.

See more: wehrli-mutation-invariance-khovanov p.5
Convention: the boundary of `U` is smooth; `U` need not be connected. -/
def MarkedRegion : Type :=
  {R : Set ℂ × Finset ℂ // (∃ u : ℂ → ℝ, ContDiff ℝ ∞ u ∧ R.1 = u ⁻¹' Iic 0 ∧
    ∀ z, u z = 0 → fderiv ℝ u z ≠ 0) ∧ ↑R.2 ⊆ frontier R.1}

/-- Near the point `p` the set `S` is a smooth hypersurface of the region `W`, transverse to the
boundary of `W`: it is the part in `W` of the zero set of a smooth function whose differential at
`p` is not zero, not even on the vectors tangent to the boundary if `p` lies on it. -/
def IsNeatAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (W S : Set E) (p : E) : Prop :=
  ∃ g : E → ℝ, ContDiff ℝ ∞ g ∧ (∀ᶠ q in 𝓝 p, q ∈ S ↔ q ∈ W ∧ g q = 0) ∧
    ∃ v, (p ∈ frontier W → v ∈ tangentConeAt ℝ (frontier W) p) ∧ fderiv ℝ g p v ≠ 0

namespace IsNeatAt

variable {U T : Set ℂ} {S : Set (ℂ × ℝ)} {p : ℂ × ℝ}

/-- Neat surfaces stay neat when the vertical coordinate is rescaled. -/
theorem of_rescale {F : Set (ℂ × ℝ)} {b : ℝ} (h : IsNeatAt (U ×ˢ univ) F (p.1, 2 * p.2 - b))
    (hS : ∀ᶠ q in 𝓝 p, q ∈ S ↔ (q.1, 2 * q.2 - b) ∈ F) : IsNeatAt (U ×ˢ univ) S p := by
  obtain ⟨g, hg, hF, v, hv, hgv⟩ := h
  let L : ℂ × ℝ →L[ℝ] ℂ × ℝ := (ContinuousLinearMap.fst ℝ ℂ ℝ).prod
    ((2 : ℝ) • ContinuousLinearMap.snd ℝ ℂ ℝ)
  let L' : ℂ × ℝ →L[ℝ] ℂ × ℝ := (ContinuousLinearMap.fst ℝ ℂ ℝ).prod
    ((2⁻¹ : ℝ) • ContinuousLinearMap.snd ℝ ℂ ℝ)
  have hf : HasFDerivAt (fun q : ℂ × ℝ => (q.1, 2 * q.2 - b)) L p :=
    hasFDerivAt_fst.prodMk ((hasFDerivAt_snd.const_mul (2 : ℝ)).sub_const b)
  have hf' : HasFDerivAt (fun q : ℂ × ℝ => (q.1, 2⁻¹ * (q.2 + b))) L' (p.1, 2 * p.2 - b) :=
    hasFDerivAt_fst.prodMk ((hasFDerivAt_snd.add_const b).const_mul (2⁻¹ : ℝ))
  have hp : (p.1, 2⁻¹ * (2 * p.2 - b + b)) = p := Prod.ext rfl (by ring)
  refine ⟨fun q => g (q.1, 2 * q.2 - b), hg.comp (by fun_prop), ?_, L' v, fun h => ?_, ?_⟩
  · have ht : Tendsto (fun q : ℂ × ℝ => (q.1, 2 * q.2 - b)) (𝓝 p) (𝓝 (p.1, 2 * p.2 - b)) :=
      hf.continuousAt
    filter_upwards [hS, ht.eventually hF] with q h1 h2
    rw [h1, h2]
    simp
  · rw [frontier_prod_univ_eq] at h hv ⊢
    have h1 := (hf'.hasFDerivWithinAt (s := frontier U ×ˢ univ)).mapsTo_tangent_cone
      (hv ⟨h.1, trivial⟩)
    rw [hp] at h1
    refine tangentConeAt_mono ?_ h1
    rintro _ ⟨q, hq, rfl⟩
    exact ⟨hq.1, trivial⟩
  · change fderiv ℝ (g ∘ fun q : ℂ × ℝ => (q.1, 2 * q.2 - b)) p (L' v) ≠ 0
    rw [((hg.differentiable (by simp) _).hasFDerivAt.comp p hf).fderiv]
    have h2 : L (L' v) = v := Prod.ext rfl (by simp [L, L'])
    simpa [h2] using hgv

/-- The product of a neat curve with an interval is a neat surface. -/
theorem prod (h : IsNeatAt U T p.1) (hS : ∀ᶠ q in 𝓝 p, q ∈ S ↔ q.1 ∈ T) :
    IsNeatAt (U ×ˢ univ) S p := by
  obtain ⟨g, hg, hT, v, hv, hgv⟩ := h
  refine ⟨fun q => g q.1, hg.comp contDiff_fst, ?_, (v, 0), fun h => ?_, ?_⟩
  · filter_upwards [hS, continuousAt_fst.eventually hT] with q h1 h2
    rw [h1, h2]
    simp
  · rw [frontier_prod_univ_eq] at h ⊢
    exact subset_tangentConeAt_prod_left (y := p.2) (t := univ) (by simp) ⟨v, hv h.1, rfl⟩
  · change fderiv ℝ (g ∘ Prod.fst) p (v, 0) ≠ 0
    rw [((hg.differentiable (by simp) p.1).hasFDerivAt.comp p hasFDerivAt_fst).fderiv]
    simpa using hgv

end IsNeatAt

namespace MarkedRegion

/-- The region `U`. -/
def carrier (R : MarkedRegion) : Set ℂ :=
  R.1.1

/-- The marked points `P`. -/
def marked (R : MarkedRegion) : Finset ℂ :=
  R.1.2

/-- The compact curves in the region `U` that are properly embedded with boundary `P`. -/
def Curve (R : MarkedRegion) : Type :=
  {O : Set ℂ // IsCompact O ∧ (∀ p ∈ O, IsNeatAt R.carrier O p) ∧
    O ∩ frontier R.carrier = R.marked}

variable {R : MarkedRegion}

namespace Curve

/-- The points of the curve. -/
def carrier (O : R.Curve) : Set ℂ :=
  O.1

theorem isCompact (O : R.Curve) : IsCompact O.carrier :=
  O.2.1

theorem isNeatAt (O : R.Curve) : ∀ p ∈ O.carrier, IsNeatAt R.carrier O.carrier p :=
  O.2.2.1

theorem inter_frontier (O : R.Curve) : O.carrier ∩ frontier R.carrier = R.marked :=
  O.2.2.2

end Curve

/-- The surface `S` with the dots `D` is a **decorated cobordism** from the curve `O₁` to the curve
`O₂`: a compact surface in `U × [0, 1]`, not necessarily connected or orientable, which is smooth
and transverse to the side wall, meets the side wall in the vertical segments over `P`, and is a
product with an interval near the bottom `O₁` and near the top `O₂`, together with finitely many
points inside, the dots. -/
def IsDecoratedCobordism (O₁ O₂ : R.Curve) (S D : Set (ℂ × ℝ)) : Prop :=
  IsCompact S ∧ (∀ p ∈ S, p.2 ∈ Ioo (0 : ℝ) 1 → IsNeatAt (R.carrier ×ˢ univ) S p) ∧
    (∃ ε : ℝ, 0 < ε ∧ ∀ (z : ℂ) (t : ℝ), (t < ε → ((z, t) ∈ S ↔ z ∈ O₁.carrier ∧ 0 ≤ t)) ∧
      (1 - ε < t → ((z, t) ∈ S ↔ z ∈ O₂.carrier ∧ t ≤ 1))) ∧
    S ∩ frontier R.carrier ×ˢ univ = ↑R.marked ×ˢ Icc 0 1 ∧
    D.Finite ∧ D ⊆ S ∩ interior R.carrier ×ˢ Ioo 0 1

/-- The decorated cobordisms from the curve `O₁` to the curve `O₂`. -/
def DecoratedCobordism (O₁ O₂ : R.Curve) : Type :=
  {X : Set (ℂ × ℝ) × Set (ℂ × ℝ) // IsDecoratedCobordism O₁ O₂ X.1 X.2}

/-- The continuous family `H s`, for `s` in `[0, 1]`, of homeomorphisms of `ℂ × ℝ` is an **isotopy**
of `U × [0, 1]`: it starts at the identity, fixes the points at the bottom and the top, below and
above, and moves the points over the boundary of `U` and outside it only vertically. -/
def IsIsotopy (R : MarkedRegion) (H : I → ℂ × ℝ ≃ₜ ℂ × ℝ) : Prop :=
  (Continuous fun x : I × ℂ × ℝ => H x.1 x.2) ∧ H 0 = Homeomorph.refl _ ∧
    (∀ s q, q.2 ∉ Ioo (0 : ℝ) 1 → H s q = q) ∧ ∀ s q, q.1 ∉ interior R.carrier → (H s q).1 = q.1

namespace IsIsotopy

/-- An isotopy fixes the points at the bottom and the top, below and above. -/
theorem eq_self {H : I → ℂ × ℝ ≃ₜ ℂ × ℝ} (hH : R.IsIsotopy H) (s : I) :
    ∀ q, q.2 ∉ Ioo (0 : ℝ) 1 → H s q = q :=
  hH.2.2.1 s

/-- An isotopy may be squeezed vertically. -/
theorem squeeze {H : I → ℂ × ℝ ≃ₜ ℂ × ℝ} (hH : R.IsIsotopy H) {b : ℝ} (h0 : 0 ≤ b) (h1 : b ≤ 1) :
    R.IsIsotopy fun s => (squeeze b).symm.trans ((H s).trans (squeeze b)) := by
  refine ⟨(Supplements.squeeze b).continuous.comp (hH.1.comp (continuous_fst.prodMk
    ((Supplements.squeeze b).symm.continuous.comp continuous_snd))), ?_, fun s q hq => ?_,
      fun s q hq => hH.2.2.2 s ((Supplements.squeeze b).symm q) hq⟩
  · ext1 q
    simp [hH.2.1]
  · have h2 : ((Supplements.squeeze b).symm q).2 ∉ Ioo (0 : ℝ) 1 := fun h => by
      have h3 : 0 < 2 * q.2 - b := h.1
      have h4 : 2 * q.2 - b < 1 := h.2
      exact hq ⟨by linarith, by linarith⟩
    rw [Homeomorph.trans_apply, Homeomorph.trans_apply, hH.eq_self s _ h2,
      Homeomorph.apply_symm_apply]

/-- A vertical reparametrisation is the end of an isotopy. -/
theorem exists_of_isReparam (R : MarkedRegion) {φ : ℝ → ℝ} (h : IsReparam φ) :
    ∃ H, R.IsIsotopy H ∧ ∀ q, H 1 q = (q.1, φ q.2) := by
  obtain ⟨hc, hφ, h⟩ := h
  have hm : ∀ s : I, StrictMono fun t => (1 - (s : ℝ)) * t + s * φ t := fun s x y hxy => by
    rcases s.2.1.eq_or_lt with h0 | h0
    · simp [← h0, hxy]
    · nlinarith [hφ hxy, s.2.2]
  have he : ∀ (s : I) t, t ∉ Ioo (0 : ℝ) 1 → (1 - (s : ℝ)) * t + s * φ t = t := fun s t ht => by
    rw [h t ht]
    ring
  have hs : ∀ s : I, Function.Surjective fun t => (1 - (s : ℝ)) * t + s * φ t := fun s =>
    Continuous.surjective (by fun_prop)
      (tendsto_id.congr' ((eventually_ge_atTop 1).mono fun t ht =>
        (he s t fun h => h.2.not_ge ht).symm))
      (tendsto_id.congr' ((eventually_le_atBot 0).mono fun t ht =>
        (he s t fun h => h.1.not_ge ht).symm))
  refine ⟨fun s => (Homeomorph.refl ℂ).prodCongr
    (StrictMono.orderIsoOfSurjective _ (hm s) (hs s)).toHomeomorph, ⟨?_, ?_, fun s q hq => ?_,
      fun _ _ _ => rfl⟩, fun q => ?_⟩
  · show Continuous fun x : I × ℂ × ℝ => (x.2.1, (1 - (x.1 : ℝ)) * x.2.2 + x.1 * φ x.2.2)
    fun_prop
  · ext1 q
    exact Prod.ext rfl (by show (1 - ((0 : I) : ℝ)) * q.2 + (0 : I) * φ q.2 = q.2; simp)
  · exact Prod.ext rfl (he s _ hq)
  · exact Prod.ext rfl (by show (1 - ((1 : I) : ℝ)) * q.2 + (1 : I) * φ q.2 = φ q.2; simp)

end IsIsotopy

/-- The map `e` is an open **ball** in the inside of `U × [0, 1]`: a smooth embedding of the space
`ℂ × ℝ`. -/
def IsBall (R : MarkedRegion) (e : ℂ × ℝ → ℂ × ℝ) : Prop :=
  ContDiff ℝ ∞ e ∧ Function.Injective e ∧ (∀ q, Function.Bijective (fderiv ℝ e q)) ∧
    range e ⊆ interior R.carrier ×ˢ Ioo 0 1

/-- A ball stays one when it is squeezed vertically. -/
theorem IsBall.squeeze {e : ℂ × ℝ → ℂ × ℝ} (he : R.IsBall e) {b : ℝ} (h0 : 0 ≤ b) (h1 : b ≤ 1) :
    R.IsBall fun q => squeeze b (e q) :=
  have h := isWindow_squeeze (U := interior R.carrier) ⟨he.1, he.2.1, he.2.2.1, he.2.2.2⟩ h0 h1
  ⟨h.1, h.2, h.3, h.4⟩

namespace DecoratedCobordism

variable {O₁ O₂ O₃ O₄ : R.Curve}

/-- The points of the surface. -/
def surface (X : DecoratedCobordism O₁ O₂) : Set (ℂ × ℝ) :=
  X.1.1

/-- The dots. -/
def dots (X : DecoratedCobordism O₁ O₂) : Set (ℂ × ℝ) :=
  X.1.2

section

variable (X : DecoratedCobordism O₁ O₂)

theorem isCompact : IsCompact X.surface :=
  X.2.1

theorem isNeatAt :
    ∀ p ∈ X.surface, p.2 ∈ Ioo (0 : ℝ) 1 → IsNeatAt (R.carrier ×ˢ univ) X.surface p :=
  X.2.2.1

theorem exists_collar : ∃ ε : ℝ, 0 < ε ∧ ∀ (z : ℂ) (t : ℝ),
    (t < ε → ((z, t) ∈ X.surface ↔ z ∈ O₁.carrier ∧ 0 ≤ t)) ∧
      (1 - ε < t → ((z, t) ∈ X.surface ↔ z ∈ O₂.carrier ∧ t ≤ 1)) :=
  X.2.2.2.1

theorem inter_wall : X.surface ∩ frontier R.carrier ×ˢ univ = ↑R.marked ×ˢ Icc 0 1 :=
  X.2.2.2.2.1

theorem finite_dots : X.dots.Finite :=
  X.2.2.2.2.2.1

theorem dots_subset : X.dots ⊆ X.surface ∩ interior R.carrier ×ˢ Ioo 0 1 :=
  X.2.2.2.2.2.2

end

/-- The decorated cobordisms `X` and `Y` are isotopic: an isotopy of `U × [0, 1]` carries the
surface and the dots of `X` to those of `Y`. -/
def Isotopic (X Y : DecoratedCobordism O₁ O₂) : Prop :=
  ∃ H, R.IsIsotopy H ∧ H 1 '' X.surface = Y.surface ∧ H 1 '' X.dots = Y.dots

/-- The points of a decorated cobordism lie at levels between `0` and `1`. -/
theorem snd_mem (X : DecoratedCobordism O₁ O₂) : ∀ p ∈ X.surface, p.2 ∈ Icc (0 : ℝ) 1 :=
  fun p hp => by
    obtain ⟨ε, hε, h⟩ := X.exists_collar
    exact ⟨not_lt.1 fun h0 => h0.not_ge (((h p.1 p.2).1 (h0.trans hε)).1 hp).2,
      not_lt.1 fun h1 => h1.not_ge (((h p.1 p.2).2 (by linarith)).1 hp).2⟩

/-- The dots of a decorated cobordism lie at levels between `0` and `1`. -/
theorem snd_mem_of_mem_dots (X : DecoratedCobordism O₁ O₂) : ∀ p ∈ X.dots, p.2 ∈ Icc (0 : ℝ) 1 :=
  fun _ hp => Ioo_subset_Icc_self (X.dots_subset hp).2.2

/-- A stack of decorated cobordisms is a decorated cobordism. -/
theorem isDecoratedCobordism_stack (X : DecoratedCobordism O₁ O₂) (Y : DecoratedCobordism O₂ O₃) :
    IsDecoratedCobordism O₁ O₃ (stack Y.surface X.surface) (stack Y.dots X.dots) := by
  refine ⟨?_, fun p hp hp2 => ?_, ?_, ?_, ?_, ?_⟩
  · rw [stack_eq_union]
    exact (X.isCompact.image (by fun_prop)).union (Y.isCompact.image (by fun_prop))
  · rcases lt_trichotomy p.2 (1 / 2) with h | h | h
    · have h1 : ∀ᶠ q : ℂ × ℝ in 𝓝 p, q ∈ stack Y.surface X.surface ↔
          (q.1, 2 * q.2 - 0) ∈ X.surface := by
        filter_upwards [continuousAt_snd.eventually_lt_const h] with q hq
        rw [sub_zero]
        exact or_iff_left fun h => by linarith [(Y.snd_mem _ h).1]
      exact .of_rescale (X.isNeatAt _ (h1.self_of_nhds.1 hp) ⟨by linarith [hp2.1], by linarith⟩) h1
    · obtain ⟨ε, hε, hX⟩ := X.exists_collar
      obtain ⟨δ, hδ, hY⟩ := Y.exists_collar
      have h1 : ∀ᶠ q : ℂ × ℝ in 𝓝 p, q ∈ stack Y.surface X.surface ↔ q.1 ∈ O₂.carrier := by
        filter_upwards [continuousAt_snd.eventually_lt_const (u := 1 / 2 + δ / 2) (by linarith),
          continuousAt_snd.eventually_const_lt (u := 1 / 2 - ε / 2) (by linarith)] with q h1 h2
        refine (or_congr ((hX q.1 (2 * q.2)).2 (by linarith))
          ((hY q.1 (2 * q.2 - 1)).1 (by linarith))).trans ?_
        rw [← and_or_left, and_iff_left]
        exact (le_total (2 * q.2) 1).imp_right fun h => by linarith
      exact .prod (O₂.isNeatAt _ (h1.self_of_nhds.1 hp)) h1
    · have h1 : ∀ᶠ q : ℂ × ℝ in 𝓝 p, q ∈ stack Y.surface X.surface ↔
          (q.1, 2 * q.2 - 1) ∈ Y.surface := by
        filter_upwards [continuousAt_snd.eventually_const_lt h] with q hq
        exact or_iff_right fun h => by linarith [(X.snd_mem _ h).2]
      exact .of_rescale (Y.isNeatAt _ (h1.self_of_nhds.1 hp) ⟨by linarith, by linarith [hp2.2]⟩) h1
  · obtain ⟨ε, hε, hX⟩ := X.exists_collar
    obtain ⟨δ, hδ, hY⟩ := Y.exists_collar
    refine ⟨min (min ε δ / 2) (1 / 2), by positivity, fun z t => ⟨fun h => ?_, fun h => ?_⟩⟩
    · have h1 := h.trans_le (min_le_right _ _)
      have h2 := h.trans_le (min_le_left _ _)
      have h3 := min_le_left ε δ
      rw [mem_stack, (hX z (2 * t)).1 (by linarith),
        or_iff_left fun h => by linarith [(Y.snd_mem _ h).1]]
      exact and_congr_right fun _ => ⟨fun h => by linarith, fun h => by linarith⟩
    · have h1 := min_le_right (min ε δ / 2) (1 / 2)
      have h2 := min_le_left (min ε δ / 2) (1 / 2)
      have h3 := min_le_right ε δ
      rw [mem_stack, (hY z (2 * t - 1)).2 (by linarith),
        or_iff_right fun h => by linarith [(X.snd_mem _ h).2]]
      exact and_congr_right fun _ => ⟨fun h => by linarith, fun h => by linarith⟩
  · ext ⟨z, t⟩
    have hX := Set.ext_iff.1 X.inter_wall (z, 2 * t)
    have hY := Set.ext_iff.1 Y.inter_wall (z, 2 * t - 1)
    simp only [mem_inter_iff, mem_prod, mem_univ, and_true, mem_Icc, mem_stack] at hX hY ⊢
    rw [or_and_right, hX, hY, ← and_or_left]
    refine and_congr_right fun _ => ⟨?_, fun h => (le_total (2 * t) 1).imp
      (fun h1 => ⟨by linarith, h1⟩) fun h1 => ⟨by linarith, by linarith⟩⟩
    rintro (h | h) <;> exact ⟨by linarith, by linarith⟩
  · rw [stack_eq_union]
    exact (X.finite_dots.image _).union (Y.finite_dots.image _)
  · rintro ⟨z, t⟩ (h | h)
    · obtain ⟨h1, h2, h3, h4⟩ := X.dots_subset h
      exact ⟨Or.inl h1, h2, by simp only at h3 h4 ⊢; linarith, by simp only at h3 h4 ⊢; linarith⟩
    · obtain ⟨h1, h2, h3, h4⟩ := Y.dots_subset h
      exact ⟨Or.inr h1, h2, by simp only at h3 h4 ⊢; linarith, by simp only at h3 h4 ⊢; linarith⟩

/-- The decorated cobordism `Y` stacked on top of the decorated cobordism `X`. -/
def comp (X : DecoratedCobordism O₁ O₂) (Y : DecoratedCobordism O₂ O₃) : DecoratedCobordism O₁ O₃ :=
  ⟨(stack Y.surface X.surface, stack Y.dots X.dots), isDecoratedCobordism_stack X Y⟩

/-- The curtain over a curve, without dots. -/
def id (O : R.Curve) : DecoratedCobordism O O :=
  ⟨(curtain O.carrier, ∅), O.isCompact.prod isCompact_Icc,
    fun p hp hp2 => .prod (O.isNeatAt _ hp.1) <| by
      filter_upwards [continuousAt_snd.eventually (isOpen_Ioo.mem_nhds hp2)] with q hq
      exact and_iff_left ⟨hq.1.le, hq.2.le⟩,
    ⟨1, one_pos, fun z t => ⟨fun h => and_congr_right fun _ => and_iff_left h.le,
      fun h => and_congr_right fun _ => and_iff_right (by linarith)⟩⟩,
    by rw [curtain, prod_inter_prod, O.inter_frontier, inter_univ], finite_empty, empty_subset _⟩

/-! ### The laws of stacking up to isotopy -/

/-- Isotopic decorated cobordisms are isotopic below a third one. -/
theorem Isotopic.comp_right {X X' : DecoratedCobordism O₁ O₂} (h : X.Isotopic X')
    (Y : DecoratedCobordism O₂ O₃) : (X.comp Y).Isotopic (X'.comp Y) := by
  obtain ⟨H, hH, h1, h2⟩ := h
  have key : ∀ {C D E : Set (ℂ × ℝ)}, H 1 '' D = E → (∀ q ∈ C, q.2 ∈ Icc (0 : ℝ) 1) →
      (squeeze 0).symm.trans ((H 1).trans (squeeze 0)) '' stack C D = stack C E := fun hD hC => by
    rw [stack_eq_squeeze, stack_eq_squeeze, image_union, squeeze_image_squeeze_self, hD,
      squeeze_image_squeeze (Or.inl ⟨rfl, rfl⟩) (hH.eq_self 1) hC]
  exact ⟨_, hH.squeeze le_rfl zero_le_one, key h1 Y.snd_mem, key h2 Y.snd_mem_of_mem_dots⟩

/-- Isotopic decorated cobordisms are isotopic above a third one. -/
theorem Isotopic.comp_left {Y Y' : DecoratedCobordism O₂ O₃} (h : Y.Isotopic Y')
    (X : DecoratedCobordism O₁ O₂) : (X.comp Y).Isotopic (X.comp Y') := by
  obtain ⟨H, hH, h1, h2⟩ := h
  have key : ∀ {C D E : Set (ℂ × ℝ)}, H 1 '' C = E → (∀ q ∈ D, q.2 ∈ Icc (0 : ℝ) 1) →
      (squeeze 1).symm.trans ((H 1).trans (squeeze 1)) '' stack C D = stack E D := fun hC hD => by
    rw [stack_eq_squeeze, stack_eq_squeeze, image_union, squeeze_image_squeeze_self, hC,
      squeeze_image_squeeze (Or.inr ⟨rfl, rfl⟩) (hH.eq_self 1) hD]
  exact ⟨_, hH.squeeze zero_le_one le_rfl, key h1 X.snd_mem, key h2 X.snd_mem_of_mem_dots⟩

/-- Decorated cobordisms that differ by a vertical reparametrisation are isotopic. -/
theorem isotopic_of_isReparam {X Y : DecoratedCobordism O₁ O₂} {φ : ℝ → ℝ} (h : IsReparam φ)
    (hs : ∀ (z : ℂ) (t : ℝ), (z, t) ∈ X.surface ↔ (z, φ t) ∈ Y.surface)
    (hd : ∀ (z : ℂ) (t : ℝ), (z, t) ∈ X.dots ↔ (z, φ t) ∈ Y.dots) : X.Isotopic Y := by
  obtain ⟨H, hH, h1⟩ := IsIsotopy.exists_of_isReparam R h
  have key : ∀ {C D : Set (ℂ × ℝ)}, (∀ (z : ℂ) (t : ℝ), (z, t) ∈ C ↔ (z, φ t) ∈ D) →
      H 1 '' C = D := fun {C D} hCD => by
    have : C = H 1 ⁻¹' D := by
      ext q
      rw [mem_preimage, h1]
      exact hCD q.1 q.2
    rw [this, (H 1).surjective.image_preimage]
  exact ⟨H, hH, key hs, key hd⟩

/-- Near the bottom and near the top there are no dots, and the surface is a product. -/
theorem exists_levels (X : DecoratedCobordism O₁ O₂) : ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧
    (∀ (z : ℂ) (t : ℝ), t ≤ ε → ((z, t) ∈ X.surface ↔ z ∈ O₁.carrier ∧ 0 ≤ t) ∧ (z, t) ∉ X.dots) ∧
      ∀ (z : ℂ) (t : ℝ), 1 - ε ≤ t →
        ((z, t) ∈ X.surface ↔ z ∈ O₂.carrier ∧ t ≤ 1) ∧ (z, t) ∉ X.dots := by
  obtain ⟨η, hη, h⟩ := X.exists_collar
  have hlt : ∀ {a : ℝ}, 0 < a → ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε < a := fun h =>
    nhdsWithin_le_nhds (eventually_lt_nhds h)
  have hd : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ p ∈ X.dots, ε < p.2 ∧ ε < 1 - p.2 :=
    (eventually_all_finite X.finite_dots).2 fun p hp =>
      (hlt (X.dots_subset hp).2.2.1).and (hlt (sub_pos.2 (X.dots_subset hp).2.2.2))
  obtain ⟨ε, hε, hεη, hε1, hε0⟩ :=
    (hd.and ((hlt hη).and ((hlt one_pos).and self_mem_nhdsWithin))).exists
  exact ⟨ε, hε0, hε1,
    fun z t ht => ⟨(h z t).1 (ht.trans_lt hεη), fun hz => (hε _ hz).1.not_ge ht⟩,
    fun z t ht => ⟨(h z t).2 (by linarith), fun hz => (hε _ hz).2.not_ge (by simp only; linarith)⟩⟩

/-- A decorated cobordism on top of the curtain over its bottom edge is isotopic to it. -/
theorem isotopic_id_comp (X : DecoratedCobordism O₁ O₂) : ((id O₁).comp X).Isotopic X := by
  obtain ⟨ε, hε, hε1, hbot, -⟩ := X.exists_levels
  obtain ⟨φ, hφ, h⟩ := exists_reparam_curtain_below hε hε1
  refine isotopic_of_isReparam hφ (h _ _ (fun z t ht => (hbot z t ht).1) fun p hp =>
    (X.snd_mem p hp).2) ?_
  have h1 := h X.dots ∅ (fun z t ht => iff_of_false (hbot z t ht).2 fun h => h.1) fun p hp =>
    (X.snd_mem_of_mem_dots p hp).2
  rwa [curtain, empty_prod] at h1

/-- The curtain over the top edge of a decorated cobordism on top of it is isotopic to it. -/
theorem isotopic_comp_id (X : DecoratedCobordism O₁ O₂) : (X.comp (id O₂)).Isotopic X := by
  obtain ⟨ε, hε, hε1, -, htop⟩ := X.exists_levels
  obtain ⟨φ, hφ, h⟩ := exists_reparam_curtain_above hε hε1
  refine isotopic_of_isReparam hφ (h _ _ (fun z t ht => (htop z t ht).1) fun p hp =>
    (X.snd_mem p hp).1) ?_
  have h1 := h X.dots ∅ (fun z t ht => iff_of_false (htop z t ht).2 fun h => h.1) fun p hp =>
    (X.snd_mem_of_mem_dots p hp).1
  rwa [curtain, empty_prod] at h1

/-- Stacking is associative up to isotopy. -/
theorem isotopic_assoc (X : DecoratedCobordism O₁ O₂) (Y : DecoratedCobordism O₂ O₃)
    (Z : DecoratedCobordism O₃ O₄) : (X.comp (Y.comp Z)).Isotopic ((X.comp Y).comp Z) := by
  obtain ⟨φ, hφ, h⟩ := exists_reparam_assoc
  exact isotopic_of_isReparam hφ (h _ _ _ X.snd_mem Y.snd_mem Z.snd_mem)
    (h _ _ _ X.snd_mem_of_mem_dots Y.snd_mem_of_mem_dots Z.snd_mem_of_mem_dots)

/-! ### The local relations -/

/-- In the ball `e` the decorated cobordism `X` is the surface `A` with the dots `D`. -/
def LooksLike (X : DecoratedCobordism O₁ O₂) (e : ℂ × ℝ → ℂ × ℝ) (A D : Set (ℂ × ℝ)) : Prop :=
  e ⁻¹' X.surface = A ∧ e ⁻¹' X.dots = D

/-- The decorated cobordisms `X` and `Y` are identical outside the ball `e`. -/
def AgreeOff (X Y : DecoratedCobordism O₁ O₂) (e : ℂ × ℝ → ℂ × ℝ) : Prop :=
  X.surface \ range e = Y.surface \ range e ∧ X.dots \ range e = Y.dots \ range e

variable {X X' : DecoratedCobordism O₁ O₂} {Y Y' : DecoratedCobordism O₂ O₃} {e : ℂ × ℝ → ℂ × ℝ}
  {A D : Set (ℂ × ℝ)}

/-- A stack looks in a ball of its lower half like the lower surface. -/
theorem LooksLike.comp_right (he : R.IsBall e) (h : X.LooksLike e A D)
    (Y : DecoratedCobordism O₂ O₃) : (X.comp Y).LooksLike (fun q => squeeze 0 (e q)) A D :=
  ⟨(preimage_stack_lower he.2.2.2 Y.snd_mem).trans h.1,
    (preimage_stack_lower he.2.2.2 Y.snd_mem_of_mem_dots).trans h.2⟩

/-- A stack looks in a ball of its upper half like the upper surface. -/
theorem LooksLike.comp_left (he : R.IsBall e) (h : Y.LooksLike e A D)
    (X : DecoratedCobordism O₁ O₂) : (X.comp Y).LooksLike (fun q => squeeze 1 (e q)) A D :=
  ⟨(preimage_stack_upper he.2.2.2 X.snd_mem).trans h.1,
    (preimage_stack_upper he.2.2.2 X.snd_mem_of_mem_dots).trans h.2⟩

/-- Stacks with the same upper surface agree outside a ball if the lower surfaces do. -/
theorem AgreeOff.comp_right (h : X.AgreeOff X' e) (Y : DecoratedCobordism O₂ O₃) :
    (X.comp Y).AgreeOff (X'.comp Y) fun q => squeeze 0 (e q) := by
  have key : ∀ {C D E : Set (ℂ × ℝ)}, D \ range e = E \ range e →
      stack C D \ range (fun q => squeeze 0 (e q)) = stack C E \ range fun q => squeeze 0 (e q) :=
    fun hD => by
      rw [stack_eq_squeeze, stack_eq_squeeze, union_sdiff_distrib, union_sdiff_distrib,
        squeeze_image_sdiff hD]
  exact ⟨key h.1, key h.2⟩

/-- Stacks with the same lower surface agree outside a ball if the upper surfaces do. -/
theorem AgreeOff.comp_left (h : Y.AgreeOff Y' e) (X : DecoratedCobordism O₁ O₂) :
    (X.comp Y).AgreeOff (X.comp Y') fun q => squeeze 1 (e q) := by
  have key : ∀ {C D E : Set (ℂ × ℝ)}, C \ range e = E \ range e →
      stack C D \ range (fun q => squeeze 1 (e q)) = stack E D \ range fun q => squeeze 1 (e q) :=
    fun hC => by
      rw [stack_eq_squeeze, stack_eq_squeeze, union_sdiff_distrib, union_sdiff_distrib,
        squeeze_image_sdiff hC]
  exact ⟨key h.1, key h.2⟩

end DecoratedCobordism

open DecoratedCobordism

variable {O₁ O₂ O₃ : R.Curve}

/-- The linear combinations over `𝔽₂` of decorated cobordisms that are set to zero:

* the difference of two isotopic decorated cobordisms,
* a decorated cobordism with a split sphere without dots,
* a decorated cobordism with a split sphere with one dot minus the one without this sphere,
* a decorated cobordism with a neck minus the sum of the two in which the neck is replaced by two
  discs, one of which carries a dot.

The sphere, the neck and the discs lie in a ball `e`. -/
def relations (O₁ O₂ : R.Curve) : Set (DecoratedCobordism O₁ O₂ →₀ ZMod 2) :=
  {x | (∃ X Y, X.Isotopic Y ∧ x = .single X 1 - .single Y 1) ∨
    ∃ e, R.IsBall e ∧
      ((∃ X, X.LooksLike e sphere ∅ ∧ x = .single X 1) ∨
        (∃ X Y p, X.LooksLike e sphere {p} ∧ Y.LooksLike e ∅ ∅ ∧ X.AgreeOff Y e ∧
          x = .single X 1 - .single Y 1) ∨
        ∃ X Y Z p q, 0 < p.2 ∧ q.2 < 0 ∧ X.LooksLike e neck ∅ ∧ Y.LooksLike e caps {p} ∧
          Z.LooksLike e caps {q} ∧ X.AgreeOff Y e ∧ X.AgreeOff Z e ∧
            x = .single X 1 - (.single Y 1 + .single Z 1))}

/-- The relations hold below a decorated cobordism. -/
theorem relations_comp_right {x : DecoratedCobordism O₁ O₂ →₀ ZMod 2} (h : x ∈ relations O₁ O₂)
    (Y : DecoratedCobordism O₂ O₃) :
    Finsupp.lmapDomain _ (ZMod 2) (·.comp Y) x ∈ relations O₁ O₃ := by
  have hs : ∀ X : DecoratedCobordism O₁ O₂,
      Finsupp.lmapDomain (ZMod 2) (ZMod 2) (·.comp Y) (.single X 1) = .single (X.comp Y) 1 :=
    fun X => Finsupp.mapDomain_single
  rcases h with ⟨X, X', h, rfl⟩ | ⟨e, he, h⟩
  · exact Or.inl ⟨_, _, h.comp_right Y, by simp only [hs, map_sub]⟩
  · refine Or.inr ⟨_, he.squeeze le_rfl zero_le_one, ?_⟩
    rcases h with ⟨X, hX, rfl⟩ | ⟨X, X', p, hX, hX', h, rfl⟩ |
      ⟨X, X₁, X₂, p, q, hp, hq, hX, h₁, h₂, h₁', h₂', rfl⟩
    · exact Or.inl ⟨_, hX.comp_right he Y, hs X⟩
    · exact Or.inr (Or.inl ⟨_, _, p, hX.comp_right he Y, hX'.comp_right he Y, h.comp_right Y,
        by simp only [hs, map_sub]⟩)
    · exact Or.inr (Or.inr ⟨_, _, _, p, q, hp, hq, hX.comp_right he Y, h₁.comp_right he Y,
        h₂.comp_right he Y, h₁'.comp_right Y, h₂'.comp_right Y,
          by simp only [hs, map_sub, map_add]⟩)

/-- The relations hold on top of a decorated cobordism. -/
theorem relations_comp_left {y : DecoratedCobordism O₂ O₃ →₀ ZMod 2} (h : y ∈ relations O₂ O₃)
    (X : DecoratedCobordism O₁ O₂) :
    Finsupp.lmapDomain _ (ZMod 2) X.comp y ∈ relations O₁ O₃ := by
  have hs : ∀ Y : DecoratedCobordism O₂ O₃,
      Finsupp.lmapDomain (ZMod 2) (ZMod 2) X.comp (.single Y 1) = .single (X.comp Y) 1 :=
    fun Y => Finsupp.mapDomain_single
  rcases h with ⟨Y, Y', h, rfl⟩ | ⟨e, he, h⟩
  · exact Or.inl ⟨_, _, h.comp_left X, by simp only [hs, map_sub]⟩
  · refine Or.inr ⟨_, he.squeeze zero_le_one le_rfl, ?_⟩
    rcases h with ⟨Y, hY, rfl⟩ | ⟨Y, Y', p, hY, hY', h, rfl⟩ |
      ⟨Y, Y₁, Y₂, p, q, hp, hq, hY, h₁, h₂, h₁', h₂', rfl⟩
    · exact Or.inl ⟨_, hY.comp_left he X, hs Y⟩
    · exact Or.inr (Or.inl ⟨_, _, p, hY.comp_left he X, hY'.comp_left he X, h.comp_left X,
        by simp only [hs, map_sub]⟩)
    · exact Or.inr (Or.inr ⟨_, _, _, p, q, hp, hq, hY.comp_left he X, h₁.comp_left he X,
        h₂.comp_left he X, h₁'.comp_left X, h₂'.comp_left X, by simp only [hs, map_sub, map_add]⟩)

/-- The morphisms from the curve `O₁` to the curve `O₂`: the linear combinations over `𝔽₂` of
decorated cobordisms, modulo isotopy and the three local relations. -/
abbrev Hom (O₁ O₂ : R.Curve) : Type :=
  (DecoratedCobordism O₁ O₂ →₀ ZMod 2) ⧸ Submodule.span (ZMod 2) (relations O₁ O₂)

namespace Hom

/-- The morphism that a decorated cobordism is. -/
def mk (X : DecoratedCobordism O₁ O₂) : Hom O₁ O₂ :=
  Submodule.Quotient.mk (.single X 1)

/-- Every morphism is a sum of decorated cobordisms. -/
theorem induction {p : Hom O₁ O₂ → Prop} (f : Hom O₁ O₂) (mk : ∀ X, p (mk X)) (zero : p 0)
    (add : ∀ f g, p f → p g → p (f + g)) : p f := by
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ f
  induction x using Finsupp.induction_linear with
  | zero => exact zero
  | add x y hx hy => exact add _ _ hx hy
  | single X a =>
    obtain rfl | rfl : a = 0 ∨ a = 1 := by revert a; decide
    · rwa [Finsupp.single_zero]
    · exact mk X

/-- The combinations in the relations are zero. -/
theorem mk_eq_zero {x : DecoratedCobordism O₁ O₂ →₀ ZMod 2} (h : x ∈ relations O₁ O₂) :
    (Submodule.Quotient.mk x : Hom O₁ O₂) = 0 :=
  (Submodule.Quotient.mk_eq_zero _).2 (Submodule.subset_span h)

/-- Isotopic decorated cobordisms are the same morphism. -/
theorem mk_eq_of_isotopic {X Y : DecoratedCobordism O₁ O₂} (h : X.Isotopic Y) : mk X = mk Y :=
  sub_eq_zero.1 (mk_eq_zero (Or.inl ⟨X, Y, h, rfl⟩))

/-- A decorated cobordism on top of morphisms. -/
def compRight (Y : DecoratedCobordism O₂ O₃) : Hom O₁ O₂ →ₗ[ZMod 2] Hom O₁ O₃ :=
  Submodule.mapQ _ _ (Finsupp.lmapDomain _ (ZMod 2) (·.comp Y))
    (Submodule.span_le.2 fun _ hx => Submodule.subset_span (relations_comp_right hx Y))

/-- Morphisms on top of a decorated cobordism. -/
def compLeft (X : DecoratedCobordism O₁ O₂) : Hom O₂ O₃ →ₗ[ZMod 2] Hom O₁ O₃ :=
  Submodule.mapQ _ _ (Finsupp.lmapDomain _ (ZMod 2) X.comp)
    (Submodule.span_le.2 fun _ hy => Submodule.subset_span (relations_comp_left hy X))

/-- Composition of morphisms by stacking: the second one is put on top of the first one. -/
def comp : Hom O₁ O₂ →ₗ[ZMod 2] Hom O₂ O₃ →ₗ[ZMod 2] Hom O₁ O₃ :=
  Submodule.liftQ _ (Finsupp.linearCombination (ZMod 2) compLeft) <| Submodule.span_le.2 fun x hx =>
    LinearMap.ext fun g => by
      induction g using induction with
      | zero => simp
      | add g h hg hh => rw [map_add, map_add, hg, hh]
      | mk Y =>
        have h : LinearMap.applyₗ (mk Y) ∘ₗ
            Finsupp.linearCombination (ZMod 2) (compLeft (O₁ := O₁)) =
              compRight Y ∘ₗ Submodule.mkQ _ := by
          ext X
          simp [compLeft, compRight, mk]
        exact (LinearMap.congr_fun h x).trans
          ((congrArg (compRight Y) (mk_eq_zero hx)).trans (map_zero _))

/-- The composition of two decorated cobordisms is their stack. -/
theorem comp_mk (X : DecoratedCobordism O₁ O₂) (Y : DecoratedCobordism O₂ O₃) :
    comp (mk X) (mk Y) = mk (X.comp Y) := by
  simp [comp, compLeft, mk]

end Hom

/-- The curves and the linear combinations of decorated cobordisms between them. -/
instance instCategory (R : MarkedRegion) : Category.{0} R.Curve where
  Hom := Hom
  id O := Hom.mk (.id O)
  comp f g := Hom.comp f g
  id_comp f := by
    induction f using Hom.induction with
    | zero => simp
    | add f g hf hg => rw [map_add, hf, hg]
    | mk X => exact (Hom.comp_mk _ X).trans (Hom.mk_eq_of_isotopic X.isotopic_id_comp)
  comp_id f := by
    induction f using Hom.induction with
    | zero => simp
    | add f g hf hg => rw [map_add, LinearMap.add_apply, hf, hg]
    | mk X => exact (Hom.comp_mk X _).trans (Hom.mk_eq_of_isotopic X.isotopic_comp_id)
  assoc f g h := by
    induction f using Hom.induction with
    | zero => simp
    | add f f' hf hf' => simp [hf, hf']
    | mk X =>
      induction g using Hom.induction with
      | zero => simp
      | add g g' hg hg' => simp [hg, hg']
      | mk Y =>
        induction h using Hom.induction with
        | zero => simp
        | add h h' hh hh' => simp [hh, hh']
        | mk Z =>
          rw [Hom.comp_mk, Hom.comp_mk, Hom.comp_mk, Hom.comp_mk]
          exact (Hom.mk_eq_of_isotopic (X.isotopic_assoc Y Z)).symm

/-- **Wehrli's category of decorated cobordisms** over a closed region `U` of the plane with a
finite set `P` of marked points on its boundary.  The objects are the compact curves in `U` that are
properly embedded with boundary `P`.  The morphisms are the linear combinations over `𝔽₂` of
decorated cobordisms in `U × [0, 1]`, modulo isotopy, the sphere relation, the dot relation and the
neck-cutting relation.  They are composed by stacking.

Over the closed unit disc the embeddings may be forgotten: there is an equivalence to the category
`KhovanovB.Wehrli.CobEll`, by `Supplements.MarkedRegion.IsDisc.exists_isEquivalence`.

See more: wehrli-mutation-invariance-khovanov p.5
Convention: the boundary of `U` is smooth; surfaces are products near the bottom and the top, which every surface is after a small isotopy; an isotopy is a continuous family of homeomorphisms that moves the points of the side wall vertically; balls are open and smoothly embedded. -/
abbrev CobEll (R : MarkedRegion) : Cat.{0, 0} :=
  ⟨R.Curve, instCategory R⟩

namespace CobEll

instance instPreadditive (R : MarkedRegion) : Preadditive (CobEll R) where
  homGroup O O' := inferInstanceAs (AddCommGroup (Hom O O'))
  add_comp _ _ _ f g h := LinearMap.congr_fun (Hom.comp.map_add f g) h
  comp_add _ _ _ f g h := (Hom.comp f).map_add g h

instance instLinear (R : MarkedRegion) : Linear (ZMod 2) (CobEll R) where
  homModule O O' := inferInstanceAs (Module (ZMod 2) (Hom O O'))
  smul_comp _ _ _ r f g := LinearMap.congr_fun (Hom.comp.map_smul r f) g
  comp_smul _ _ _ f r g := (Hom.comp f).map_smul r g

end CobEll

end MarkedRegion

end Supplements
