/-
Equivariant extension of maps given in an open chart whose translates may coincide.
-/
import Canon.Lemmas.Covering.EquivariantSupport

/-!
# Equivariant extension from an open chart with a stabiliser

Let a group `G` act on a space `X` and let `χ : D → X` be an open embedding.  A self-map `f` of
`D` which is compatible with the elements of `G` that carry a point of the chart to a point of
the chart (`g • χ d = χ d'` implies `g • χ (f d) = χ (f d')`) extends to the self-map of `X`
that sends `g • χ d` to `g • χ (f d)` and fixes the points outside the translates of the chart
(`MulAction.equivariantExtend`).  The extension commutes with `G`.

Unlike `MulAction.smulExtend`, the translates of the chart need not be pairwise disjoint: a
translate may meet the chart, as it does for a neighbourhood of a cusp that is invariant under a
parabolic subgroup.  Continuity is obtained from the open cover of `X` by the translates of the
chart and the complement of the translates of a set `χ '' W` off which the maps are the
identity, provided the union of these translates is closed; no compactness is needed.

## Main definitions and statements

* `MulAction.equivariantExtend`: the extension.
* `MulAction.continuous_equivariantExtend`: continuity, with a parameter.
* `IsQuotientCoveringMap.exists_homeomorph_isotopicB_of_open_chart`: for a quotient covering map,
  an isotopy of the chart extends to a homeomorphism of the total space commuting with the group
  which covers a homeomorphism of the base isotopic to the identity.
-/

open Topology Set Filter

open scoped unitInterval

namespace MulAction

variable {X D G : Type*} [Group G] [MulAction G X]

/-- The *equivariant extension* of a self-map `f` of the domain `D` of a chart `χ : D → X`: at a
point `g • χ d` its value is `g • χ (f d)` (when `f` is compatible with the group elements that
carry a point of the chart to a point of the chart), and at the points that lie in no translate
of the chart it is the identity. -/
noncomputable def equivariantExtend (G : Type*) [Group G] [MulAction G X] (χ : D → X)
    (f : D → D) (x : X) : X :=
  open Classical in
  if h : ∃ (g : G) (d : D), g • χ d = x then h.choose • χ (f h.choose_spec.choose) else x

/-- The equivariant extension of `f` sends `g • χ d` to `g • χ (f d)`. -/
theorem equivariantExtend_smul {χ : D → X} {f : D → D}
    (hf : ∀ (g : G) (d d' : D), g • χ d = χ d' → g • χ (f d) = χ (f d')) (g : G) (d : D) :
    equivariantExtend G χ f (g • χ d) = g • χ (f d) := by
  have h : ∃ (g' : G) (d' : D), g' • χ d' = g • χ d := ⟨g, d, rfl⟩
  rw [equivariantExtend, dif_pos h]
  have h1 : (g⁻¹ * h.choose) • χ h.choose_spec.choose = χ d := by
    rw [mul_smul, h.choose_spec.choose_spec, inv_smul_smul]
  have h2 := hf _ _ _ h1
  rw [mul_smul, inv_smul_eq_iff] at h2
  exact h2

/-- The equivariant extension fixes the points that lie in no translate of the chart. -/
theorem equivariantExtend_of_forall_ne (χ : D → X) (f : D → D) {x : X}
    (hx : ∀ (g : G) (d : D), g • χ d ≠ x) : equivariantExtend G χ f x = x := by
  rw [equivariantExtend, dif_neg]
  rintro ⟨g, d, h⟩
  exact hx g d h

/-- A point lies in a translate of the chart, or in none. -/
theorem exists_smul_eq_or_forall_ne (G : Type*) [Group G] [MulAction G X] (χ : D → X) (x : X) :
    (∃ (g : G) (d : D), g • χ d = x) ∨ ∀ (g : G) (d : D), g • χ d ≠ x := by
  by_cases h : ∃ (g : G) (d : D), g • χ d = x
  · exact Or.inl h
  · exact Or.inr fun g d hgd => h ⟨g, d, hgd⟩

/-- The equivariant extension commutes with the group. -/
theorem equivariantExtend_smul_eq {χ : D → X} {f : D → D}
    (hf : ∀ (g : G) (d d' : D), g • χ d = χ d' → g • χ (f d) = χ (f d')) (g : G) (x : X) :
    equivariantExtend G χ f (g • x) = g • equivariantExtend G χ f x := by
  rcases exists_smul_eq_or_forall_ne G χ x with ⟨h, d, rfl⟩ | hx
  · rw [← mul_smul, equivariantExtend_smul hf, equivariantExtend_smul hf, mul_smul]
  · rw [equivariantExtend_of_forall_ne χ f hx, equivariantExtend_of_forall_ne]
    intro h d hd
    exact hx (g⁻¹ * h) d (by rw [mul_smul, hd, inv_smul_smul])

/-- The equivariant extensions of two maps, of which the first is a left inverse of the second,
have the same property. -/
theorem equivariantExtend_equivariantExtend {χ : D → X} {f f' : D → D}
    (hf : ∀ (g : G) (d d' : D), g • χ d = χ d' → g • χ (f d) = χ (f d'))
    (hf' : ∀ (g : G) (d d' : D), g • χ d = χ d' → g • χ (f' d) = χ (f' d'))
    (hff : ∀ d, f' (f d) = d) (x : X) :
    equivariantExtend G χ f' (equivariantExtend G χ f x) = x := by
  rcases exists_smul_eq_or_forall_ne G χ x with ⟨g, d, rfl⟩ | hx
  · rw [equivariantExtend_smul hf, equivariantExtend_smul hf', hff]
  · rw [equivariantExtend_of_forall_ne χ f hx, equivariantExtend_of_forall_ne χ f' hx]

variable [TopologicalSpace X] [TopologicalSpace D]

/-- **Continuity of the equivariant extension, with a parameter.**  Let `χ : D → X` be an open
embedding and `F : T × D → D` a continuous family of self-maps of `D`, compatible with the group
elements that carry a point of the chart to a point of the chart, and equal to the identity off
a set `W` such that the union of the translates of `χ '' W` is closed.  Then the equivariant
extensions of the maps `F (t, ·)` form a continuous map on `T × X`. -/
theorem continuous_equivariantExtend [ContinuousConstSMul G X] {χ : D → X}
    (hχ : IsOpenEmbedding χ) {W : Set D} (hW : IsClosed (⋃ g : G, (g • ·) '' (χ '' W)))
    {T : Type*} [TopologicalSpace T] {F : T × D → D} (hF : Continuous F)
    (hFW : ∀ t, ∀ d ∉ W, F (t, d) = d)
    (hFG : ∀ (t : T) (g : G) (d d' : D), g • χ d = χ d' →
      g • χ (F (t, d)) = χ (F (t, d'))) :
    Continuous fun q : T × X => equivariantExtend G χ (fun d => F (q.1, d)) q.2 := by
  rw [continuous_iff_continuousAt]
  rintro ⟨t, x⟩
  rcases exists_smul_eq_or_forall_ne G χ x with ⟨g, d, rfl⟩ | hx
  · -- in a translate of the chart the extension is the family read through the chart
    have hg : IsOpenEmbedding fun d : D => g • χ d :=
      (Homeomorph.smul g).isOpenEmbedding.comp hχ
    have hprod : IsOpenEmbedding (Prod.map (id : T → T) fun d : D => g • χ d) :=
      IsOpenEmbedding.id.prodMap hg
    have hcomp : (fun q : T × X => equivariantExtend G χ (fun d => F (q.1, d)) q.2) ∘
        Prod.map (id : T → T) (fun d : D => g • χ d) = fun q : T × D => g • χ (F q) := by
      funext q
      exact equivariantExtend_smul (hFG q.1) g q.2
    have hc : ContinuousAt ((fun q : T × X => equivariantExtend G χ (fun d => F (q.1, d)) q.2) ∘
        Prod.map (id : T → T) (fun d : D => g • χ d)) (t, d) := by
      rw [hcomp]
      exact ((continuous_const_smul g).comp (hχ.continuous.comp hF)).continuousAt
    exact hprod.continuousAt_iff.1 hc
  · -- off the translates of `χ '' W` the extension is the identity
    have hxW : x ∉ ⋃ g : G, (g • ·) '' (χ '' W) := by
      rintro hmem
      obtain ⟨g, _, ⟨d, -, rfl⟩, hgd⟩ := mem_iUnion.1 hmem
      exact hx g d hgd
    have hopen : IsOpen (Prod.snd ⁻¹' (⋃ g : G, (g • ·) '' (χ '' W))ᶜ : Set (T × X)) :=
      hW.isOpen_compl.preimage continuous_snd
    have heq : (fun q : T × X => equivariantExtend G χ (fun d => F (q.1, d)) q.2) =ᶠ[𝓝 (t, x)]
        Prod.snd := by
      filter_upwards [hopen.mem_nhds (show (t, x) ∈ _ from hxW)] with q hq
      rcases exists_smul_eq_or_forall_ne G χ q.2 with ⟨g, d, hgd⟩ | hq'
      · have hd : d ∉ W := fun hdW => hq (mem_iUnion.2 ⟨g, χ d, ⟨d, hdW, rfl⟩, hgd⟩)
        rw [← hgd, equivariantExtend_smul (hFG q.1), hFW q.1 d hd]
      · exact equivariantExtend_of_forall_ne χ _ hq'
    exact continuousAt_snd.congr heq.symm

end MulAction

namespace IsQuotientCoveringMap

variable {X S D G : Type*} [Group G] [MulAction G X] [TopologicalSpace X] [TopologicalSpace S]
  [TopologicalSpace D] {p : X → S}

/-- **Equivariant extension of an isotopy given in an open chart.**  Let `p : X → S` be a
quotient covering map for `G` and `χ : D → X` an open embedding such that a group element which
carries one point of the chart into the chart carries the whole chart into itself.  Let `F` be
an isotopy of `D` starting at the identity, compatible with these group elements, whose stages
fix the points off a set `W` such that the union of the translates of `χ '' W` is closed.  Then
there are a homeomorphism `Ψ` of `X` commuting with `G` and the homeomorphism `ψ` of `S` that it
covers, such that `Ψ` is the end of the isotopy, read through the chart, on every translate of
the chart, fixes the points outside these translates, and `ψ` is isotopic to the identity. -/
theorem exists_homeomorph_isotopicB_of_open_chart (hp : IsQuotientCoveringMap p G) {χ : D → X}
    (hχ : IsOpenEmbedding χ)
    (hstab : ∀ (g : G) (d d' : D), g • χ d = χ d' → ∀ e : D, g • χ e ∈ range χ) {W : Set D}
    (hW : IsClosed (⋃ g : G, (g • ·) '' (χ '' W))) (F : C(I × D, D))
    (hF : ∀ t, IsHomeomorph fun d => F (t, d)) (hFW : ∀ t, ∀ d ∉ W, F (t, d) = d)
    (hFG : ∀ (t : I) (g : G) (d d' : D), g • χ d = χ d' →
      g • χ (F (t, d)) = χ (F (t, d')))
    (hF0 : ∀ d, F (0, d) = d) :
    ∃ (Ψ : X ≃ₜ X) (ψ : S ≃ₜ S), (∀ (g : G) (x : X), Ψ (g • x) = g • Ψ x) ∧
      (∀ x, ψ (p x) = p (Ψ x)) ∧ (∀ (g : G) (d : D), Ψ (g • χ d) = g • χ (F (1, d))) ∧
      (∀ x, (∀ (g : G) (d : D), g • χ d ≠ x) → Ψ x = x) ∧ (Homeomorph.refl S).IsotopicB ψ := by
  have := hp.toContinuousConstSMul
  -- the stages and their inverses
  let e : I → D ≃ₜ D := fun t => (hF t).homeomorph
  have he : ∀ t d, e t d = F (t, d) := fun t d => rfl
  have heW : ∀ t, ∀ d ∉ W, (e t).symm d = d := fun t d hd => by
    rw [Homeomorph.symm_apply_eq, he, hFW t d hd]
  have heG : ∀ (t : I) (g : G) (d d' : D), g • χ d = χ d' →
      g • χ ((e t).symm d) = χ ((e t).symm d') := by
    intro t g d d' h
    obtain ⟨d'', hd''⟩ := hstab g d d' h ((e t).symm d)
    have h1 := hFG t g _ _ hd''.symm
    rw [← he, Homeomorph.apply_symm_apply, h, ← he] at h1
    rw [← hd'', (e t).eq_symm_apply.2 (hχ.injective h1).symm]
  -- the extended isotopy
  let F' : C(I × X, X) :=
    ⟨fun q => MulAction.equivariantExtend G χ (fun d => F (q.1, d)) q.2,
      MulAction.continuous_equivariantExtend hχ hW F.continuous hFW hFG⟩
  have hF'G : ∀ (t : I) (g : G) (x : X), F' (t, g • x) = g • F' (t, x) := fun t g x =>
    MulAction.equivariantExtend_smul_eq (hFG t) g x
  have hF' : ∀ t, IsHomeomorph fun x => F' (t, x) := by
    intro t
    have hinv : Continuous fun x : X => MulAction.equivariantExtend G χ (e t).symm x := by
      have h := MulAction.continuous_equivariantExtend (G := G) (T := Unit) hχ hW
        (F := fun q : Unit × D => (e t).symm q.2) ((e t).symm.continuous.comp continuous_snd)
        (fun _ => heW t) (fun _ => heG t)
      exact h.comp (Continuous.prodMk (continuous_const (y := ())) continuous_id)
    let Ψt : X ≃ₜ X :=
      { toFun := fun x => F' (t, x)
        invFun := MulAction.equivariantExtend G χ (e t).symm
        left_inv := fun x => MulAction.equivariantExtend_equivariantExtend (hFG t) (heG t)
          (fun d => (e t).symm_apply_apply d) x
        right_inv := fun x => MulAction.equivariantExtend_equivariantExtend (heG t) (hFG t)
          (fun d => (e t).apply_symm_apply d) x
        continuous_toFun := F'.continuous.comp (Continuous.prodMk continuous_const continuous_id)
        continuous_invFun := hinv }
    exact Ψt.isHomeomorph
  have hF'0 : ∀ x, F' (0, x) = Homeomorph.refl X x := by
    intro x
    change MulAction.equivariantExtend G χ (fun d => F (0, d)) x = x
    rcases MulAction.exists_smul_eq_or_forall_ne G χ x with ⟨g, d, rfl⟩ | hx
    · rw [MulAction.equivariantExtend_smul (hFG 0), hF0]
    · exact MulAction.equivariantExtend_of_forall_ne χ _ hx
  let Ψ : X ≃ₜ X := (hF' 1).homeomorph
  have hΨ : ∀ x, F' (1, x) = Ψ x := fun _ => rfl
  have hiso := hp.isotopicB_descend F' hF' hF'G (Homeomorph.refl X) Ψ hF'0 hΨ
  rw [hp.descend_refl] at hiso
  exact ⟨Ψ, _, fun g x => hF'G 1 g x, fun x => hp.descend_apply Ψ _ x,
    fun g d => MulAction.equivariantExtend_smul (hFG 1) g d,
    fun x hx => MulAction.equivariantExtend_of_forall_ne χ (fun d => F (1, d)) hx, hiso⟩

end IsQuotientCoveringMap
