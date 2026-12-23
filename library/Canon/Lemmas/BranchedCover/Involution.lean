/-
The quotient by an involution that has a tubular neighbourhood of its fixed circles is a double
branched covering.
-/
import Canon.Lemmas.BranchedCover.Models

/-!
# Quotients by involutions as double branched coverings

Let `τ` be a continuous involution of a Hausdorff space `E` and let `p : E → X` be a quotient map
whose fibres are the orbits `{x, τ x}`.  Suppose that the fixed points of `τ` lie in the image of
an open embedding `Φ : Y × ℂ → E` in which `τ` is the half turn `(y, z) ↦ (y, -z)` of the plane
factor.  Then `p` is a double covering of `X` branched along the image of the fixed points: it
evenly covers, with two sheets, every point off that image, and near every point of the image it
is the map `(z, t) ↦ (z², t)` in suitable charts.

## Main results

* `BranchedCover.isOpenEmbedding_of_involution`: the map `(y, z²) ↦ p (Φ (y, z))` is an open
  embedding of `Y × ℂ` into `X`.
* `BranchedCover.isEvenlyCovered_of_involution`, `BranchedCover.exists_charts_sq_of_involution`:
  the two halves of the statement that the quotient map `p` is a double covering branched along
  `p '' {x | τ x = x}`.
* `BranchedCover.exists_charts_sq_of_involution_prod`: the same for tubes around several curves,
  an open embedding of `Y × ℂ` with `Y` locally a line; `exists_charts_sq_of_involution_at` needs
  such a tube around the given fixed point only.

This file contains lemmas only, and does not use the definition of double branched coverings.
-/

open Set Topology

noncomputable section

namespace BranchedCover

variable {E X : Type*} [TopologicalSpace E] [TopologicalSpace X]

/-- The map `(y, z) ↦ (y, z²)` of `Y × ℂ` is a quotient map. -/
theorem isQuotientMap_prod_sq (Y : Type*) [TopologicalSpace Y] :
    IsQuotientMap (fun q : Y × ℂ => (q.1, q.2 ^ 2)) :=
  (IsOpenMap.id.prodMap isOpenMap_sq).isQuotientMap (by fun_prop) fun q => by
    obtain ⟨v, hv⟩ := sq_surjective q.2
    exact ⟨(q.1, v), Prod.ext rfl hv⟩

section Involution

variable {Y : Type*} [TopologicalSpace Y] {p : E → X} {τ : E → E} {Φ : Y × ℂ → E}

omit [TopologicalSpace E] [TopologicalSpace X] [TopologicalSpace Y] in
/-- Let the fibres of `p` be the orbits of an involution `τ`, and let `Φ` be a map of `Y × ℂ`
that carries the half turn `(y, z) ↦ (y, -z)` to `τ`.  Then `p (Φ (y, z))` depends only on
`(y, z²)`: for any choice `r` of square roots, it is `p (Φ (y, r (z²)))`. -/
theorem apply_sqrt_sq_of_involution (hfib : ∀ x y, p x = p y ↔ y = x ∨ y = τ x)
    (hΦτ : ∀ q : Y × ℂ, τ (Φ q) = Φ (q.1, -q.2)) {r : ℂ → ℂ} (hr : ∀ w, r w ^ 2 = w)
    (q : Y × ℂ) : p (Φ (q.1, r (q.2 ^ 2))) = p (Φ q) := by
  rcases (sq_eq_sq_iff q.2 (r (q.2 ^ 2))).1 (hr _).symm with h | h
  · rw [h]
  · rw [h, ← hΦτ q]
    exact ((hfib (Φ q) (τ (Φ q))).2 (Or.inr rfl)).symm

/-- Let `p` be a quotient map whose fibres are the orbits of a continuous involution `τ`, and let
`Φ` be an open embedding of `Y × ℂ` that carries the half turn `(y, z) ↦ (y, -z)` to `τ`.  Then
the map `(y, w) ↦ p (Φ (y, r w))`, for any choice `r` of square roots, is an open embedding: it is
the map that `p ∘ Φ` induces on the quotient of `Y × ℂ` by the half turn. -/
theorem isOpenEmbedding_of_involution (hp : IsQuotientMap p) (hτ : Continuous τ)
    (hττ : ∀ x, τ (τ x) = x) (hfib : ∀ x y, p x = p y ↔ y = x ∨ y = τ x)
    (hΦ : IsOpenEmbedding Φ) (hΦτ : ∀ q : Y × ℂ, τ (Φ q) = Φ (q.1, -q.2)) {r : ℂ → ℂ}
    (hr : ∀ w, r w ^ 2 = w) : IsOpenEmbedding fun q : Y × ℂ => p (Φ (q.1, r q.2)) := by
  have hS := isQuotientMap_prod_sq Y
  have hΨS : ∀ q : Y × ℂ, p (Φ (q.1, r (q.2 ^ 2))) = p (Φ q) :=
    apply_sqrt_sq_of_involution hfib hΦτ hr
  refine IsOpenEmbedding.of_continuous_injective_isOpenMap ?_ ?_ ?_
  · refine hS.continuous_iff.2 ?_
    have : (fun q : Y × ℂ => p (Φ (q.1, r q.2))) ∘ (fun q : Y × ℂ => (q.1, q.2 ^ 2))
        = p ∘ Φ := funext hΨS
    rw [this]
    exact hp.continuous.comp hΦ.continuous
  · intro q q' h
    have h2 : (q'.1, r q'.2) = (q.1, r q.2) ∨ (q'.1, r q'.2) = (q.1, -r q.2) := by
      rcases (hfib _ _).1 h with h1 | h1
      · exact Or.inl (hΦ.injective h1)
      · rw [hΦτ] at h1
        exact Or.inr (hΦ.injective h1)
    have h3 : q'.1 = q.1 := by
      rcases h2 with h2 | h2
      · exact (Prod.mk.inj h2).1
      · exact (Prod.mk.inj h2).1
    have h4 : q'.2 = q.2 := by
      rw [← hr q'.2, ← hr q.2]
      rcases h2 with h2 | h2
      · rw [(Prod.mk.inj h2).2]
      · rw [(Prod.mk.inj h2).2, neg_sq]
    exact (Prod.ext h3 h4).symm
  · intro U hU
    have hopen : IsOpenMap p := isOpenMap_of_involution hp hτ hττ hfib
    have himg : (fun q : Y × ℂ => p (Φ (q.1, r q.2))) '' U
        = p '' (Φ '' ((fun q : Y × ℂ => (q.1, q.2 ^ 2)) ⁻¹' U)) := by
      ext x
      constructor
      · rintro ⟨q, hq, rfl⟩
        refine ⟨Φ (q.1, r q.2), ⟨(q.1, r q.2), ?_, rfl⟩, rfl⟩
        show (q.1, r q.2 ^ 2) ∈ U
        rw [hr]
        exact hq
      · rintro ⟨_, ⟨q, hq, rfl⟩, rfl⟩
        exact ⟨(q.1, q.2 ^ 2), hq, hΨS q⟩
    rw [himg]
    exact hopen _ (hΦ.isOpenMap _ (hU.preimage hS.continuous))

/-- Let `τ` be a continuous involution of a Hausdorff space `E` and `p : E → X` a quotient map
whose fibres are the orbits `{x, τ x}`.  Then `p` evenly covers, with two sheets, every point off
the image of the fixed points of `τ`. -/
theorem isEvenlyCovered_of_involution [T2Space E] (hp : IsQuotientMap p) (hτ : Continuous τ)
    (hττ : ∀ x, τ (τ x) = x) (hfib : ∀ x y, p x = p y ↔ y = x ∨ y = τ x) {x : X}
    (hx : x ∉ p '' {x | τ x = x}) : IsEvenlyCovered p x (Fin 2) := by
  obtain ⟨e, rfl⟩ := hp.surjective x
  exact isEvenlyCovered_fin_two_of_involution hp hτ hττ hfib fun h => hx ⟨e, h, rfl⟩

/-- **The quotient by an involution is branched at a fixed point in a tube.**  Let `τ` be a
continuous involution of a space `E` and `p : E → X` a quotient map whose fibres are the orbits
`{x, τ x}`.  If `Φ : Y × ℂ → E`, `Y` a 1-manifold, is an open embedding that carries the half turn
`(y, z) ↦ (y, -z)` to `τ` and `τ` fixes `Φ q₀`, then near `p (Φ q₀)` the map `p` is
`(z, t) ↦ (z², t)` in suitable charts: there are a chart `e'` around that point and a chart `e`
defined on the whole preimage of the domain of `e'`, with `e' ∘ p = (z, t) ↦ (z², t) ∘ e` there,
the image of `e` being the whole preimage of the image of `e'`, and `e'` carries the image of the
fixed points to the axis `z = 0`. -/
theorem exists_charts_sq_of_involution_at (hY : ∀ y : Y, ∃ a : OpenPartialHomeomorph Y ℝ,
    y ∈ a.source) (hp : IsQuotientMap p)
    (hτ : Continuous τ) (hττ : ∀ x, τ (τ x) = x) (hfib : ∀ x y, p x = p y ↔ y = x ∨ y = τ x)
    (hΦ : IsOpenEmbedding Φ) (hΦτ : ∀ q : Y × ℂ, τ (Φ q) = Φ (q.1, -q.2)) {q₀ : Y × ℂ}
    (he₀ : τ (Φ q₀) = Φ q₀) :
    ∃ (e : OpenPartialHomeomorph E (ℂ × ℝ)) (e' : OpenPartialHomeomorph X (ℂ × ℝ)),
      p (Φ q₀) ∈ e'.source ∧ e.source = p ⁻¹' e'.source ∧
      e.target = (fun q : ℂ × ℝ => (q.1 ^ 2, q.2)) ⁻¹' e'.target ∧
      (∀ y ∈ e.source, e' (p y) = ((e y).1 ^ 2, (e y).2)) ∧
      ∀ x ∈ e'.source, x ∈ p '' {x | τ x = x} ↔ (e' x).1 = 0 := by
  have hq₀ : q₀.2 = 0 := by
    have h1 : τ (Φ q₀) = Φ q₀ := he₀
    rw [hΦτ] at h1
    have h2 : -q₀.2 = q₀.2 := (Prod.mk.inj (hΦ.injective h1)).2
    exact self_eq_neg.1 h2.symm
  -- square roots, and the induced open embedding of the quotient solid torus
  have hr : ∀ w : ℂ, Function.surjInv sq_surjective w ^ 2 = w :=
    Function.surjInv_eq sq_surjective
  set r : ℂ → ℂ := Function.surjInv sq_surjective with hrdef
  have hΨS : ∀ q : Y × ℂ, p (Φ (q.1, r (q.2 ^ 2))) = p (Φ q) :=
    apply_sqrt_sq_of_involution hfib hΦτ hr
  have hΨ : IsOpenEmbedding fun q : Y × ℂ => p (Φ (q.1, r q.2)) :=
    isOpenEmbedding_of_involution hp hτ hττ hfib hΦ hΦτ hr
  set Ψ : Y × ℂ → X := fun q => p (Φ (q.1, r q.2)) with hΨdef
  -- the model charts of the solid torus
  obtain ⟨a, ha⟩ := hY q₀.1
  obtain ⟨e₁, e₁', hb₁, hs₁, ht₁, hcomm₁, hB₁⟩ :=
    exists_charts_prod_sq a (b := (q₀.1, (0 : ℂ))) ha
  have hmemS : ∀ q : Y × ℂ, q ∈ e₁.source ↔ (q.1, q.2 ^ 2) ∈ e₁'.source := fun q => by
    rw [hs₁]
    rfl
  have : Nonempty (Y × ℂ) := ⟨q₀⟩
  refine ⟨(hΦ.toOpenPartialHomeomorph Φ).symm.trans e₁,
    (hΨ.toOpenPartialHomeomorph Ψ).symm.trans e₁', ?_, ?_, ?_, ?_, ?_⟩
  · -- the base point
    rw [OpenPartialHomeomorph.trans_source]
    have hb'' : p (Φ q₀) = Ψ (q₀.1, 0) := by
      rw [hΨdef]
      simp only
      have h0 : r (0 : ℂ) = 0 := by
        have := hr (0 : ℂ)
        simpa using this
      rw [h0, ← hq₀]
    refine ⟨?_, ?_⟩
    · rw [OpenPartialHomeomorph.symm_source, IsOpenEmbedding.toOpenPartialHomeomorph_target,
        hb'']
      exact mem_range_self _
    · rw [mem_preimage, hb'', IsOpenEmbedding.toOpenPartialHomeomorph_left_inv]
      exact hb₁
  · -- the source upstairs is the preimage of the source downstairs
    ext y
    simp only [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source,
      IsOpenEmbedding.toOpenPartialHomeomorph_target, mem_inter_iff, mem_preimage, mem_range]
    constructor
    · rintro ⟨⟨q, rfl⟩, hq⟩
      rw [IsOpenEmbedding.toOpenPartialHomeomorph_left_inv] at hq
      refine ⟨⟨(q.1, q.2 ^ 2), hΨS q⟩, ?_⟩
      rw [← hΨS q]
      show (hΨ.toOpenPartialHomeomorph Ψ).symm (Ψ (q.1, q.2 ^ 2)) ∈ e₁'.source
      rw [IsOpenEmbedding.toOpenPartialHomeomorph_left_inv]
      exact (hmemS q).1 hq
    · rintro ⟨⟨q', hq'⟩, hq''⟩
      rw [← hq'] at hq''
      change (hΨ.toOpenPartialHomeomorph Ψ).symm (Ψ q') ∈ e₁'.source at hq''
      rw [IsOpenEmbedding.toOpenPartialHomeomorph_left_inv] at hq''
      have hq'S : ((q'.1, r q'.2).1, (q'.1, r q'.2).2 ^ 2) = q' := Prod.ext rfl (hr q'.2)
      have h1 : p y = p (Φ (q'.1, r q'.2)) := hq'.symm
      rcases (hfib _ _).1 h1.symm with h2 | h2
      · refine ⟨⟨(q'.1, r q'.2), h2.symm⟩, ?_⟩
        rw [h2, IsOpenEmbedding.toOpenPartialHomeomorph_left_inv, hmemS, hq'S]
        exact hq''
      · rw [hΦτ] at h2
        refine ⟨⟨(q'.1, -r q'.2), h2.symm⟩, ?_⟩
        rw [h2, IsOpenEmbedding.toOpenPartialHomeomorph_left_inv, hmemS]
        have : ((q'.1, -r q'.2).1, (q'.1, -r q'.2).2 ^ 2) = q' := by
          refine Prod.ext rfl ?_
          show (-r q'.2) ^ 2 = q'.2
          rw [neg_sq, hr]
        rw [this]
        exact hq''
  · -- the targets
    rw [OpenPartialHomeomorph.trans_target, OpenPartialHomeomorph.trans_target,
      OpenPartialHomeomorph.symm_target, OpenPartialHomeomorph.symm_target,
      IsOpenEmbedding.toOpenPartialHomeomorph_source,
      IsOpenEmbedding.toOpenPartialHomeomorph_source, preimage_univ, preimage_univ,
      inter_univ, inter_univ, ht₁]
  · -- the map in the charts
    intro y hy
    simp only [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source,
      IsOpenEmbedding.toOpenPartialHomeomorph_target, mem_inter_iff, mem_preimage,
      mem_range] at hy
    obtain ⟨⟨q, rfl⟩, hq⟩ := hy
    rw [IsOpenEmbedding.toOpenPartialHomeomorph_left_inv] at hq
    have h1 : ((hΦ.toOpenPartialHomeomorph Φ).symm.trans e₁) (Φ q) = e₁ q := by
      rw [OpenPartialHomeomorph.trans_apply, IsOpenEmbedding.toOpenPartialHomeomorph_left_inv]
    have h2 : ((hΨ.toOpenPartialHomeomorph Ψ).symm.trans e₁') (p (Φ q))
        = e₁' (q.1, q.2 ^ 2) := by
      rw [OpenPartialHomeomorph.trans_apply, ← hΨS q]
      show e₁' ((hΨ.toOpenPartialHomeomorph Ψ).symm (Ψ (q.1, q.2 ^ 2))) = _
      rw [IsOpenEmbedding.toOpenPartialHomeomorph_left_inv]
    rw [h1, h2]
    exact hcomm₁ q hq
  · -- the branch set in the chart
    intro x hx
    simp only [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source,
      IsOpenEmbedding.toOpenPartialHomeomorph_target, mem_inter_iff, mem_preimage,
      mem_range] at hx
    obtain ⟨⟨q', rfl⟩, hq'⟩ := hx
    rw [IsOpenEmbedding.toOpenPartialHomeomorph_left_inv] at hq'
    have h1 : ((hΨ.toOpenPartialHomeomorph Ψ).symm.trans e₁') (Ψ q') = e₁' q' := by
      rw [OpenPartialHomeomorph.trans_apply, IsOpenEmbedding.toOpenPartialHomeomorph_left_inv]
    rw [h1, ← hB₁ q' hq']
    constructor
    · rintro ⟨e, he, hpe⟩
      have he' : τ e = e := he
      have h3 : Φ (q'.1, r q'.2) = e := by
        rcases (hfib _ _).1 hpe with h3 | h3
        · exact h3
        · exact h3.trans he'
      have h2 : τ (Φ (q'.1, r q'.2)) = Φ (q'.1, r q'.2) := by
        rw [h3]
        exact he'
      rw [hΦτ] at h2
      have h5 : -r q'.2 = r q'.2 := (Prod.mk.inj (hΦ.injective h2)).2
      have h6 : r q'.2 = 0 := self_eq_neg.1 h5.symm
      rw [← hr q'.2, h6]
      simp
    · intro h0
      have h6 : r q'.2 = 0 :=
        (pow_eq_zero_iff two_ne_zero).1 ((hr q'.2).trans h0)
      refine ⟨Φ (q'.1, r q'.2), ?_, rfl⟩
      show τ (Φ (q'.1, r q'.2)) = Φ (q'.1, r q'.2)
      rw [hΦτ, h6]
      simp

/-- **The quotient by an involution is branched along the image of the fixed points.**  Let `τ`
be a continuous involution of a space `E` and `p : E → X` a quotient map whose fibres are the
orbits `{x, τ x}`.  If the fixed points of `τ` lie in the image of an open embedding
`Φ : Y × ℂ → E`, `Y` a 1-manifold, that carries the half turn `(y, z) ↦ (y, -z)` to `τ`, then
near every point `b`
of the image of the fixed points the map `p` is `(z, t) ↦ (z², t)` in suitable charts: there are
a chart `e'` around `b` and a chart `e` defined on the whole preimage of the domain of `e'`, with
`e' ∘ p = (z, t) ↦ (z², t) ∘ e` there, the image of `e` being the whole preimage of the image of
`e'`, and `e'` carries the image of the fixed points to the axis `z = 0`. -/
theorem exists_charts_sq_of_involution_prod (hY : ∀ y : Y, ∃ a : OpenPartialHomeomorph Y ℝ,
    y ∈ a.source) (hp : IsQuotientMap p)
    (hτ : Continuous τ) (hττ : ∀ x, τ (τ x) = x) (hfib : ∀ x y, p x = p y ↔ y = x ∨ y = τ x)
    (hΦ : IsOpenEmbedding Φ) (hΦτ : ∀ q : Y × ℂ, τ (Φ q) = Φ (q.1, -q.2))
    (hfix : ∀ x, τ x = x → x ∈ range Φ) {b : X} (hb : b ∈ p '' {x | τ x = x}) :
    ∃ (e : OpenPartialHomeomorph E (ℂ × ℝ)) (e' : OpenPartialHomeomorph X (ℂ × ℝ)),
      b ∈ e'.source ∧ e.source = p ⁻¹' e'.source ∧
      e.target = (fun q : ℂ × ℝ => (q.1 ^ 2, q.2)) ⁻¹' e'.target ∧
      (∀ y ∈ e.source, e' (p y) = ((e y).1 ^ 2, (e y).2)) ∧
      ∀ x ∈ e'.source, x ∈ p '' {x | τ x = x} ↔ (e' x).1 = 0 := by
  obtain ⟨e₀, he₀, rfl⟩ := hb
  obtain ⟨q₀, rfl⟩ := hfix e₀ he₀
  exact exists_charts_sq_of_involution_at hY hp hτ hττ hfib hΦ hΦτ he₀

/-- The quotient by an involution whose fixed points lie in one tube `S¹ × ℂ` on which it is a half
turn is branched along their image. -/
theorem exists_charts_sq_of_involution {Φ : Circle × ℂ → E} (hp : IsQuotientMap p)
    (hτ : Continuous τ) (hττ : ∀ x, τ (τ x) = x) (hfib : ∀ x y, p x = p y ↔ y = x ∨ y = τ x)
    (hΦ : IsOpenEmbedding Φ) (hΦτ : ∀ q : Circle × ℂ, τ (Φ q) = Φ (q.1, -q.2))
    (hfix : ∀ x, τ x = x → x ∈ range Φ) {b : X} (hb : b ∈ p '' {x | τ x = x}) :
    ∃ (e : OpenPartialHomeomorph E (ℂ × ℝ)) (e' : OpenPartialHomeomorph X (ℂ × ℝ)),
      b ∈ e'.source ∧ e.source = p ⁻¹' e'.source ∧
      e.target = (fun q : ℂ × ℝ => (q.1 ^ 2, q.2)) ⁻¹' e'.target ∧
      (∀ y ∈ e.source, e' (p y) = ((e y).1 ^ 2, (e y).2)) ∧
      ∀ x ∈ e'.source, x ∈ p '' {x | τ x = x} ↔ (e' x).1 = 0 :=
  exists_charts_sq_of_involution_prod exists_chart_circle hp hτ hττ hfib hΦ hΦτ hfix hb

end Involution

end BranchedCover
