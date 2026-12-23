/-
Every properly embedded surface in the product of the three-sphere with an interval, between two
knots, is, up to isotopy, the surface of a knot cobordism.
-/
import Canon.Knot.SphereCobordism
import Canon.Lemmas.Checks.SphereCobordism.ProperSurface

/-!
# The surfaces of knot cobordisms

A knot cobordism of the library, `Knot.SphereCobordism`, is a product near its ends, and its
orientation is given by two fields of linear forms.  Here both are compared with the notion of the
literature: a compact oriented surface properly embedded in `S³ × [0, 1]`, whose oriented boundary
is `K₁` at the top minus `K₀` at the bottom.

* A surface which is a product near its ends is the surface of a knot cobordism.
* Every surface can be made a product near its ends by an isotopy that keeps the heights and fixes
  the boundary: it is transverse to the ends, since it is properly embedded, so the height is the
  coordinate of a collar, and the points of the three-sphere are slid along the lines of the collar.

## Main results

* `Checks.SphereCobordism.exists_sphereCobordism`
* `Checks.SphereCobordism.IsCobordism.exists_isotopy`
-/

open scoped Manifold ContDiff Topology
open Set Filter Module Knot Knot.OrientedSurface

noncomputable section

namespace Checks.SphereCobordism

/-- The space of the three-sphere. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

/-- The forms of a cylinder over a knot with the velocity `v`: the pair (upward vector, `v`) is
positive. -/
private def endForms (v : E4) : ((E4 × ℝ) →L[ℝ] ℝ) × ((E4 × ℝ) →L[ℝ] ℝ) :=
  (ContinuousLinearMap.snd ℝ E4 ℝ, (innerSL ℝ v).comp (ContinuousLinearMap.fst ℝ E4 ℝ))

private theorem wedge_endForms (v : E4) (hv : v ≠ 0) : 0 < wedge (endForms v) (0, 1) (v, 0) := by
  have h : wedge (endForms v) (0, 1) (v, 0) = ‖v‖ ^ 2 := by
    simp [wedge, endForms]
  rw [h]
  positivity

variable {K₀ K₁ : Link (𝓡 3) (Metric.sphere (0 : E4) 1) 1}

section Prolongation

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F] [CompactSpace F] {o : Manifold.Orientation (𝓡∂ 2) F} {g : F → E4 × ℝ}

/-- A surface prolonged by cylinders over two knots is the surface of a knot cobordism. -/
private theorem exists_sphereCobordism_of_isProlongation {C : Set (E4 × ℝ)}
    {c : E4 × ℝ → ((E4 × ℝ) →L[ℝ] ℝ) × ((E4 × ℝ) →L[ℝ] ℝ)} (hg : Continuous g)
    (hn : ∀ x, ‖(g x).1‖ = 1)
    (h : IsProlongation endForms K₀.coeSphere K₁.coeSphere o g C c) :
    ∃ S : SphereCobordism K₀ K₁, S.surface = range g ∧ ∀ (x : F) (u v : TangentSpace (𝓡∂ 2) x),
      IsPositive o x u v ↔ 0 < wedge (S.coframe (g x)) (tangentMap g x u) (tangentMap g x v) := by
  have h1 : ∀ (K : Link (𝓡 3) (Metric.sphere (0 : E4) 1) 1) (t : ℝ),
      ((∀ y, (y, t) ∈ C ↔ y ∈ K.coeSphere.carrier) ∧
        ∀ i s, c (K.coeSphere i s, t) = endForms (deriv (K.coeSphere i) s)) →
      (∀ y, (y, t) ∈ C ↔ y ∈ Subtype.val '' K.carrier) ∧
        ∀ s, 0 < wedge (c ((K 0 s : E4), t)) (0, 1) (deriv (fun r => (K 0 r : E4)) s, 0) :=
    fun K t hK => ⟨fun y => by rw [← K.carrier_coeSphere]; exact hK.1 y, fun s => by
      have h2 := hK.2 0 s
      rw [show c ((K 0 s : E4), t) = _ from h2]
      exact wedge_endForms _ (K.coeSphere.deriv_ne_zero 0 s)⟩
  obtain ⟨ε₀, hε₀, hb⟩ := h.bottom
  obtain ⟨ε₁, hε₁, ht⟩ := h.top
  have h2 : ∀ (K : Link (𝓡 3) (Metric.sphere (0 : E4) 1) 1) (y : E4),
      y ∈ K.coeSphere.carrier → ‖y‖ = 1 := by
    intro K y hy
    rw [K.carrier_coeSphere] at hy
    obtain ⟨q, -, rfl⟩ := hy
    exact mem_sphere_zero_iff_norm.1 q.2
  refine ⟨⟨C, c, fun p hp => ?_, h.exists_chart, h.inter_eq ▸ isCompact_range hg,
    ⟨ε₀, hε₀, fun t h3 => h1 K₀ t (hb t h3)⟩, ⟨ε₁, hε₁, fun t h3 => h1 K₁ t (ht t h3)⟩⟩,
    h.inter_eq, h.isPositive_iff⟩
  rcases lt_or_ge p.2 ε₀ with h3 | h3
  · exact h2 K₀ _ (((hb p.2 h3).1 p.1).1 hp)
  rcases lt_or_ge (1 - ε₁) p.2 with h4 | h4
  · exact h2 K₁ _ (((ht p.2 h4).1 p.1).1 hp)
  · obtain ⟨x, rfl⟩ : p ∈ range g := h.inter_eq ▸ ⟨hp, by linarith, by linarith⟩
    exact hn x

/-- **Surfaces with product ends are knot cobordisms.**  An oriented compact surface, embedded in
the product of the unit sphere with `[0, 1]`, which is a product near its two ends, over `K₀` and
`K₁`, is the surface of a knot cobordism whose forms are positive on exactly the positive pairs of
tangent vectors. -/
theorem exists_sphereCobordism (hg : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E4 × ℝ) ∞ g)
    (hi : Function.Injective g) (hd : ∀ x, Function.Injective (tangentMap g x))
    (hn : ∀ x, ‖(g x).1‖ = 1)
    (hb : ∀ x, (𝓡∂ 2).IsBoundaryPoint x → (g x).2 = 0 ∨ (g x).2 = 1)
    (h₀ : IsProductEnd o g K₀.coeSphere 0 1) (h₁ : IsProductEnd o g K₁.coeSphere 1 (-1)) :
    ∃ S : SphereCobordism K₀ K₁, S.surface = range g ∧ ∀ (x : F) (u v : TangentSpace (𝓡∂ 2) x),
      IsPositive o x u v ↔ 0 < wedge (S.coframe (g x)) (tangentMap g x u) (tangentMap g x v) := by
  obtain ⟨C, c, hC⟩ := exists_isProlongation wedge_endForms hg hi hd hb h₀ h₁
  exact exists_sphereCobordism_of_isProlongation hg.continuous hn hC

end Prolongation

variable {F : Type} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F] [CompactSpace F] {o : Manifold.Orientation (𝓡∂ 2) F}
  {f : F → Metric.sphere (0 : E4) 1 × unitInterval}

private local instance : Fact (finrank ℝ E4 = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩

/-- **Every properly embedded surface is a knot cobordism up to isotopy.**  A compact oriented
surface, properly embedded in the product of the three-sphere with `[0, 1]` with the oriented
boundary `K₁` at the top minus `K₀` at the bottom, moves by an isotopy, which keeps the heights and
fixes the boundary, to the surface of a knot cobordism, whose forms are positive on exactly the
positive pairs of tangent vectors. -/
theorem IsCobordism.exists_isotopy (hf : IsCobordism K₀ K₁ o f) :
    ∃ (H : ℝ → F → Metric.sphere (0 : E4) 1 × unitInterval) (S : SphereCobordism K₀ K₁),
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ 2)) ((𝓡 3).prod (𝓡∂ 1)) ∞ (fun q : ℝ × F => H q.1 q.2) ∧
      (∀ r, Function.Injective (H r) ∧
        ∀ x, Function.Injective (mfderiv (𝓡∂ 2) ((𝓡 3).prod (𝓡∂ 1)) (H r) x)) ∧
      H 0 = f ∧ (∀ r x, (H r x).2 = (f x).2) ∧
      (∀ r x, (𝓡∂ 2).IsBoundaryPoint x → H r x = f x) ∧
      S.surface = range (incl ∘ H 1) ∧ ∀ (x : F) (u v : TangentSpace (𝓡∂ 2) x),
        IsPositive o x u v ↔ 0 < wedge (S.coframe (incl (H 1 x)))
          (tangentMap (incl ∘ H 1) x u) (tangentMap (incl ∘ H 1) x v) := by
  have hfs := hf.contMDiff
  obtain ⟨H, hH, hHi, hH0, hHh, hHf, hHb, C, c, hC⟩ := exists_isotopy_isProlongation wedge_endForms
    (contMDiff_incl.comp hfs) (injective_incl.comp hf.injective) hf.injective_tangentMap
    (fun x => (f x).2.2) hf.isBoundaryPoint_iff (fun x hx => hf.not_isCriticalPoint hx) hf.bottom
    hf.top
  have hn : ∀ r x, (H r x).1 ∈ Metric.sphere (0 : E4) 1 := fun r x => by
    obtain ⟨x', hx'⟩ := hHf r x
    rw [hx']
    exact (f x').1.2
  have hHs : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E4 × ℝ) ∞ (H 1) := hH.comp (contMDiff_const.prodMk contMDiff_id)
  obtain ⟨S, hS, hSo⟩ := exists_sphereCobordism_of_isProlongation hHs.continuous
    (fun x => mem_sphere_zero_iff_norm.1 (hn 1 x)) hC
  -- the isotopy in the product of the sphere
  obtain ⟨L, hL⟩ : ∃ L : ℝ → F → Metric.sphere (0 : E4) 1 × unitInterval,
      L = fun r x => (⟨(H r x).1, hn r x⟩, (f x).2) := ⟨_, rfl⟩
  have hLH : ∀ r, incl ∘ L r = H r := fun r => funext fun x => by
    rw [hL]
    exact Prod.ext rfl (hHh r x).symm
  have hLs : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ 2)) ((𝓡 3).prod (𝓡∂ 1)) ∞
      fun q : ℝ × F => L q.1 q.2 := by
    rw [hL]
    exact ((contDiff_fst.contMDiff.comp hH).codRestrict_sphere _).prodMk
      (contMDiff_snd.comp (hfs.comp contMDiff_snd))
  refine ⟨L, S, hLs, fun r => ⟨.of_comp (f := incl) (hLH r ▸ (hHi r).1), fun x => ?_⟩,
    funext fun x => injective_incl ((congrFun (hLH 0) x).trans (congrFun hH0 x)),
    fun r x => by rw [hL], fun r x hx => injective_incl ((congrFun (hLH r) x).trans (hHb r x hx)),
    by rw [hLH]; exact hS, fun x u v => ?_⟩
  · have h1 : ContMDiff (𝓡∂ 2) ((𝓡 3).prod (𝓡∂ 1)) ∞ (L r) :=
      hLs.comp (contMDiff_const.prodMk contMDiff_id)
    exact (injective_tangentMap_incl_comp_iff h1 x).1 (by rw [hLH]; exact (hHi r).2 x)
  · have h1 := hSo x u v
    rw [← hLH 1] at h1
    exact h1

end Checks.SphereCobordism
