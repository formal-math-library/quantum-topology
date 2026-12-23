import Canon.Geometry.GX.Holonomy
import Canon.Lemmas.Geometry.GX.Circle
import Canon.Lemmas.Geometry.GX.Continuation
import Canon.Lemmas.Geometry.GX.Developing
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Topology.Homotopy.Contractible

/-!
# Tests for the holonomy representation of a `(G, X)`-manifold

Properties: a developing map has exactly one holonomy representation; each covering
transformation changes the developing map by exactly one element of `G`; the developing map
`g ∘ D` has the representation conjugated by `g`; the elements of `Γ` are covering
transformations, and every covering transformation is given by exactly one element of `Γ`; the
developing map sends the orbits of `Γ` into orbits of the image of the holonomy, and an
injective developing map has an injective holonomy.

Examples: the structure that a local homeomorphism `D`, equivariant for `ρ`, defines on an orbit
space has holonomy `ρ`; the circle `ℝ/ℤ` with its translation structure has holonomy the
inclusion of the integer translations, and with the dilation structure of parameter `c` the
homomorphism `n ↦ exp (c * n)`; a structure pulled back by a local homeomorphism into `X` has
trivial holonomy, and two different such structures on the line show that the holonomy does not
determine the structure. Non-example: the trivial homomorphism is not the holonomy of the
translation structure of the circle.
-/

namespace GX

open Topology Set Filter

section Properties

variable {G X M E Γ : Type*} [Group G] [MulAction G X] [TopologicalSpace X] [TopologicalSpace M]
  [TopologicalSpace E] [SimplyConnectedSpace E] [Group Γ] [MulAction Γ E]
  {S : Structure G X M} {p : E → M} {D : E → X} {H : Γ →* G}

/-- The holonomy representation of a developing map is unique. -/
theorem Structure.IsHolonomy.eq {H' : Γ →* G} (hH : S.IsHolonomy p D H)
    (hH' : S.IsHolonomy p D H') : H = H' := by
  obtain ⟨φ₁, e₀, hD⟩ := hH.exists_isDevelopingMap
  refine MonoidHom.ext fun γ => ?_
  refine S.eq_of_eventually_smul_eq_smul_continuation hD.rigid hD.isCoveringMap.continuous
    hD.isCoveringMap.isOpenMap hD.exists_eventually_eq_smul (e := e₀)
    (Eventually.of_forall fun e => ?_)
  rw [← hH.map_smul, ← hH'.map_smul]

/-- A developing map on a universal cover with group of covering transformations `Γ` has
exactly one holonomy representation. -/
theorem Structure.existsUnique_isHolonomy {φ₁ : OpenPartialHomeomorph M X} {e₀ : E}
    (hp : IsQuotientCoveringMap p Γ) (hD : S.IsDevelopingMap p φ₁ e₀ D) :
    ∃! H : Γ →* G, S.IsHolonomy p D H := by
  obtain ⟨H, hH⟩ := S.exists_monoidHom_forall_smul_eq_of_continuation hD.rigid hp
    hD.exists_eventually_eq_smul
  exact ⟨H, ⟨hp, ⟨φ₁, e₀, hD⟩, hH⟩, fun H' hH' => hH'.eq ⟨hp, ⟨φ₁, e₀, hD⟩, hH⟩⟩

/-- Each covering transformation `γ` changes the developing map by exactly one element of `G`,
the value of the holonomy at `γ`. -/
theorem Structure.IsHolonomy.existsUnique_forall_eq_smul (hH : S.IsHolonomy p D H) (γ : Γ) :
    ∃! g : G, ∀ e, D (γ • e) = g • D e := by
  obtain ⟨φ₁, e₀, hD⟩ := hH.exists_isDevelopingMap
  refine ⟨H γ, hH.map_smul γ, fun g hg => ?_⟩
  refine S.eq_of_eventually_smul_eq_smul_continuation hD.rigid hD.isCoveringMap.continuous
    hD.isCoveringMap.isOpenMap hD.exists_eventually_eq_smul (e := e₀)
    (Eventually.of_forall fun e => ?_)
  rw [← hH.map_smul, ← hg]

/-- The developing map `g ∘ D` has the holonomy representation of `D` conjugated by `g`. -/
theorem Structure.IsHolonomy.conj [ContinuousConstSMul G X] (hH : S.IsHolonomy p D H) (g : G) :
    S.IsHolonomy p (fun e => g • D e) ((MulAut.conj g).toMonoidHom.comp H) := by
  obtain ⟨φ₁, e₀, hD⟩ := hH.exists_isDevelopingMap
  refine ⟨hH.isQuotientCoveringMap,
    ⟨φ₁.trans (Homeomorph.smul g).toOpenPartialHomeomorph, e₀, hD.rigid, hD.isCoveringMap,
      hD.surjective, S.trans_homeomorphSMul_mem_atlas g hD.mem_atlas, ?_, ?_, ?_⟩, fun γ e => ?_⟩
  · rw [OpenPartialHomeomorph.trans_source]
    exact ⟨hD.mem_source, mem_univ _⟩
  · exact hD.eventually_eq.mono fun e he => by
      rw [he]
      rfl
  · intro e φ hφ he
    obtain ⟨k, hk⟩ := hD.exists_eventually_eq_smul e φ hφ he
    exact ⟨g * k, hk.mono fun e' he' => by rw [he', mul_smul]⟩
  · change g • D (γ • e) = (g * H γ * g⁻¹) • g • D e
    rw [hH.map_smul, mul_smul, mul_smul, inv_smul_smul]

/-- The elements of `Γ` are covering transformations: they preserve the fibres of the covering
projection. -/
theorem Structure.IsHolonomy.proj_smul (hH : S.IsHolonomy p D H) (γ : Γ) (e : E) :
    p (γ • e) = p e :=
  hH.isQuotientCoveringMap.map_smul γ

/-- Every covering transformation of the universal cover, a homeomorphism `h` of `E` with
`p ∘ h = p`, is the action of exactly one element of `Γ`. -/
theorem Structure.IsHolonomy.existsUnique_forall_eq_smul_of_comp_eq (hH : S.IsHolonomy p D H)
    (h : E ≃ₜ E) (hh : p ∘ h = p) : ∃! γ : Γ, ∀ e, h e = γ • e := by
  have hp := hH.isQuotientCoveringMap
  have := hp.toContinuousConstSMul
  obtain ⟨e₁⟩ : Nonempty E := inferInstance
  obtain ⟨γ, hγ⟩ := hp.apply_eq_iff_mem_orbit.1 (congrFun hh e₁)
  have hγ' : γ • e₁ = h e₁ := hγ
  refine ⟨γ, fun e => ?_, fun γ₁ hγ₁ => ?_⟩
  · refine congrFun (hp.isCoveringMap.eq_of_comp_eq (g₁ := h) (g₂ := fun e => γ • e)
      h.continuous (continuous_const_smul γ) ?_ e₁ hγ'.symm) e
    funext e
    rw [Function.comp_apply, Function.comp_apply, hp.map_smul, ← Function.comp_apply (f := p), hh]
  · have := hp.isCancelSMul
    refine IsCancelSMul.right_cancel γ₁ γ e₁ ?_
    rw [← hγ₁ e₁, hγ']

/-- An injective developing map has an injective holonomy representation. -/
theorem Structure.IsHolonomy.injective_of_injective (hH : S.IsHolonomy p D H)
    (hD : Function.Injective D) : Function.Injective H := by
  have := hH.isQuotientCoveringMap.isCancelSMul
  obtain ⟨e₁⟩ : Nonempty E := inferInstance
  refine (injective_iff_map_eq_one H).2 fun γ hγ => ?_
  refine IsCancelSMul.right_cancel γ 1 e₁ (hD ?_)
  rw [hH.map_smul, hγ, one_smul, one_smul]

/-- The developing map sends points in the same fibre of the covering projection to points in
the same orbit of the image of the holonomy representation. -/
theorem Structure.IsHolonomy.exists_eq_smul_of_proj_eq (hH : S.IsHolonomy p D H) {e e' : E}
    (h : p e = p e') : ∃ γ : Γ, D e = H γ • D e' := by
  obtain ⟨γ, rfl⟩ := hH.isQuotientCoveringMap.apply_eq_iff_mem_orbit.1 h
  exact ⟨γ, hH.map_smul γ e'⟩

end Properties

section Examples

variable {G X M E Γ : Type*} [Group G] [MulAction G X] [TopologicalSpace X] [TopologicalSpace M]
  [TopologicalSpace E] [SimplyConnectedSpace E] [Group Γ] [MulAction Γ E] {p : E → M}
  {D : E → X}

/-- The structure that a local homeomorphism `D : E → X`, equivariant for a homomorphism
`ρ : Γ →* G`, defines on the orbit space of the simply connected space `E` by the group `Γ` of
covering transformations has developing map `D` and holonomy representation `ρ`. -/
theorem Structure.isHolonomy_ofDeveloping
    (hG : ∀ g h : G, ∀ U : Set X, IsOpen U → U.Nonempty → (∀ x ∈ U, g • x = h • x) → g = h)
    (hp : IsQuotientCoveringMap p Γ) (hD : IsLocalHomeomorph D) (ρ : Γ →* G)
    (hρ : ∀ (γ : Γ) (e : E), D (γ • e) = ρ γ • D e) :
    (Structure.ofDeveloping hp hD ρ hρ).IsHolonomy p D ρ := by
  obtain ⟨e₀⟩ : Nonempty E := inferInstance
  obtain ⟨φ₁, hφ₁, he₀, h⟩ :=
    exists_mem_developingCharts_eventually_eq hp.isCoveringMap.isLocalHomeomorph hD e₀
  exact ⟨hp, ⟨φ₁, e₀, hG, hp.isCoveringMap, hp.surjective,
    Structure.developingCharts_subset_atlas_ofDeveloping hp hD ρ hρ hφ₁, he₀, h,
    fun e _ hφ he => Structure.eventually_eq_smul_of_mem_atlas_ofDeveloping hp hD ρ hρ e hφ he⟩,
    hρ⟩

/-- A structure pulled back by a local homeomorphism `f : M → X` has trivial holonomy, for the
developing map `f ∘ p`. -/
theorem Structure.isHolonomy_one_ofLocalHomeomorph {f : M → X}
    (hG : ∀ g h : G, ∀ U : Set X, IsOpen U → U.Nonempty → (∀ x ∈ U, g • x = h • x) → g = h)
    (hf : IsLocalHomeomorph f) (hp : IsQuotientCoveringMap p Γ) :
    (Structure.ofLocalHomeomorph G hf).IsHolonomy p (f ∘ p) (1 : Γ →* G) := by
  obtain ⟨e₀⟩ : Nonempty E := inferInstance
  obtain ⟨φ₁, he₀, rfl⟩ := hf (p e₀)
  refine ⟨hp, ⟨φ₁, e₀, hG, hp.isCoveringMap, hp.surjective,
    Structure.mem_atlas_ofLocalHomeomorph hf fun _ _ => rfl, he₀,
    Eventually.of_forall fun _ => rfl, fun e φ hφ he => ?_⟩, fun γ e => ?_⟩
  · obtain ⟨g, hg⟩ := Structure.eventually_eq_smul_of_mem_atlas_ofLocalHomeomorph hf hφ he
    exact ⟨g, hp.isCoveringMap.continuous.continuousAt.eventually hg⟩
  · rw [Function.comp_apply, hp.map_smul, MonoidHom.one_apply, one_smul]
    rfl

end Examples

section Circle

/-- The circle `ℝ/ℤ` with its translation structure has, for the identity of the line as
developing map, the holonomy representation that sends an integer translation to itself. -/
theorem isHolonomy_circleTranslation :
    circleTranslation.IsHolonomy ((↑) : ℝ → AddCircle (1 : ℝ)) id circleTranslationHom :=
  Structure.isHolonomy_ofDeveloping rigid_translation _ _ _ _

/-- The circle `ℝ/ℤ` with the dilation structure of parameter `c ≠ 0` has, for the developing
map `t ↦ exp (c * t)`, the holonomy representation that sends the translation by `n` to the
dilation by `exp (c * n)`. -/
theorem isHolonomy_circleDilation {c : ℝ} (hc : c ≠ 0) :
    (circleDilation hc).IsHolonomy ((↑) : ℝ → AddCircle (1 : ℝ)) (fun t => Real.exp (c * t))
      (circleDilationHom c) :=
  Structure.isHolonomy_ofDeveloping rigid_dilation _ _ _ _

/-- The holonomy of the translation structure of the circle sends the generator, the
translation by one, to the translation by one. -/
theorem circleTranslationHom_apply_one :
    circleTranslationHom (Multiplicative.ofAdd ⟨1, AddSubgroup.mem_zmultiples 1⟩) =
      Multiplicative.ofAdd (1 : ℝ) :=
  rfl

/-- The holonomy of the dilation structure of parameter `c` of the circle sends the generator,
the translation by one, to the dilation by `exp c`. -/
theorem circleDilationHom_apply_one (c : ℝ) :
    ((circleDilationHom c (Multiplicative.ofAdd ⟨1, AddSubgroup.mem_zmultiples 1⟩) : ℝˣ) : ℝ) =
      Real.exp c := by
  change Real.exp (c * 1) = Real.exp c
  rw [mul_one]

/-- The trivial homomorphism is not the holonomy representation of the translation structure of
the circle for the identity of the line: the translation by one moves the points. -/
theorem not_isHolonomy_circleTranslation_one :
    ¬circleTranslation.IsHolonomy ((↑) : ℝ → AddCircle (1 : ℝ)) id
      (1 : Multiplicative (AddSubgroup.zmultiples (1 : ℝ)) →* Multiplicative ℝ) := fun h => by
  have h1 := h.map_smul (Multiplicative.ofAdd ⟨1, AddSubgroup.mem_zmultiples 1⟩) 0
  rw [MonoidHom.one_apply, one_smul] at h1
  have h2 : (1 : ℝ) + 0 = 0 := h1
  norm_num at h2

/-- The holonomy does not determine the structure: the structures of the line, modelled on the
line with its translations, pulled back by the identity and by the doubling map are different,
and both have trivial holonomy. -/
theorem ofLocalHomeomorph_ne_and_isHolonomy_one :
    Structure.ofLocalHomeomorph (Multiplicative ℝ) (Homeomorph.refl ℝ).isLocalHomeomorph ≠
        Structure.ofLocalHomeomorph (Multiplicative ℝ)
          (Homeomorph.mulLeft₀ (2 : ℝ) two_ne_zero).isLocalHomeomorph ∧
      (Structure.ofLocalHomeomorph (Multiplicative ℝ)
        (Homeomorph.refl ℝ).isLocalHomeomorph).IsHolonomy (id : ℝ → ℝ) id
          (1 : (⊥ : Subgroup (Equiv.Perm ℝ)) →* Multiplicative ℝ) ∧
      (Structure.ofLocalHomeomorph (Multiplicative ℝ)
        (Homeomorph.mulLeft₀ (2 : ℝ) two_ne_zero).isLocalHomeomorph).IsHolonomy (id : ℝ → ℝ)
          (fun t => 2 * t) (1 : (⊥ : Subgroup (Equiv.Perm ℝ)) →* Multiplicative ℝ) := by
  refine ⟨fun h => ?_,
    Structure.isHolonomy_one_ofLocalHomeomorph rigid_translation _ isQuotientCoveringMap_id_bot,
    Structure.isHolonomy_one_ofLocalHomeomorph rigid_translation _ isQuotientCoveringMap_id_bot⟩
  have hmem : OpenPartialHomeomorph.refl ℝ ∈ (Structure.ofLocalHomeomorph (Multiplicative ℝ)
      (Homeomorph.mulLeft₀ (2 : ℝ) two_ne_zero).isLocalHomeomorph).atlas :=
    h ▸ Structure.mem_atlas_ofLocalHomeomorph (Homeomorph.refl ℝ).isLocalHomeomorph
      fun _ _ => rfl
  obtain ⟨g, hg⟩ := Structure.eventually_eq_smul_of_mem_atlas_ofLocalHomeomorph
    (Homeomorph.mulLeft₀ (2 : ℝ) two_ne_zero).isLocalHomeomorph hmem (mem_univ (0 : ℝ))
  have h0 : (2 : ℝ) * 0 = g.toAdd + 0 := hg.self_of_nhds
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hg
  have h1 : (2 : ℝ) * (ε / 2) = g.toAdd + ε / 2 :=
    hball (by rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hε)]; linarith)
  linarith

end Circle

end GX
