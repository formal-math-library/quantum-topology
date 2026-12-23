import Canon.Bridge.Proofs.TuraevViro.FilledModel
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.SpherePair.Existence.Points
import Canon.Lemmas.FundamentalGroup.TorusLoop
import Canon.Lemmas.Manifold3.BoundaryToriOne
import Canon.Lemmas.Manifold3.IrreducibleComplement
import Canon.Manifold3.BoundarySlope
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.FillingGluing

/-!
# The tube about the core of a filling

In the filling along `p μ + q λ` the solid torus goes on to an open tube about its core whose
meridian is that curve and whose unit longitude is the dual curve `k₂ μ - k₁ λ`.  The complement
of the core is the interior of the manifold that is filled, so it is irreducible when that
manifold is.

## Main results

* `Canon.SpherePair.IsCoreTube.isDehnFilling`
* `Canon.SpherePair.IsCoreTube.nonempty_homeomorph_compl_core`
* `Canon.SpherePair.IsCoreTube.isIrreducible_compl_core`
-/

noncomputable section

open Set Metric Topology Manifold3
open scoped Manifold

namespace Canon.SpherePair

variable {M : Type} {N : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [TopologicalSpace N]

/-- An open tube in `N` the complement of whose open unit tube is `M`, its unit torus attached to
the boundary torus by the linear map that takes a meridian to `p μ + q λ` and a longitude to
`k₂ μ - k₁ λ`. -/
structure IsCoreTube (T : BoundaryTori M 1) (p q k₁ k₂ : ℤ) (incl : M → N)
    (tube : Circle × ℂ → N) : Prop where
  isClosedEmbedding : IsClosedEmbedding incl
  isOpenEmbedding : IsOpenEmbedding tube
  range_incl : range incl = (tube '' {x | ‖x.2‖ < 1})ᶜ
  tube_torus : ∀ z u : Circle,
    tube (z, (u : ℂ)) = incl (T.torus 0 (z ^ k₂ * u ^ p, z ^ (-k₁) * u ^ q))

namespace IsCoreTube

variable {T : BoundaryTori M 1} {p q k₁ k₂ : ℤ} {incl : M → N} {tube : Circle × ℂ → N}

/-- The unit torus of the tube is the boundary torus. -/
theorem image_unit (h : IsCoreTube T p q k₁ k₂ incl tube) (hk : k₁ * p + k₂ * q = 1) :
    tube '' {x | ‖x.2‖ = 1} = incl '' range (T.torus 0) := by
  ext y
  constructor
  · rintro ⟨⟨z, w⟩, hw, rfl⟩
    exact ⟨_, mem_range_self _, (h.tube_torus z ⟨w, mem_sphere_zero_iff_norm.2 hw⟩).symm⟩
  · rintro ⟨_, ⟨t, rfl⟩, rfl⟩
    obtain ⟨⟨z, u⟩, rfl⟩ :=
      (linearGluing q p k₂ k₁ (by linear_combination hk)).surjective t
    exact ⟨(z, (u : ℂ)), Circle.norm_coe u, h.tube_torus z u⟩

/-- The open unit tube misses the manifold. -/
theorem notMem_range (h : IsCoreTube T p q k₁ k₂ incl tube) {x : Circle × ℂ} (hx : ‖x.2‖ < 1) :
    tube x ∉ range incl := by
  rw [h.range_incl]
  exact fun hn => hn ⟨x, hx, rfl⟩

/-- Off the closed unit tube lies the manifold without its torus. -/
theorem compl_closedTube (h : IsCoreTube T p q k₁ k₂ incl tube) (hk : k₁ * p + k₂ * q = 1) :
    (tube '' {x | ‖x.2‖ ≤ 1})ᶜ = incl '' (range (T.torus 0))ᶜ := by
  rw [image_compl_eq_range_sdiff_image h.isClosedEmbedding.injective, ← h.image_unit hk,
    h.range_incl, sdiff_eq, ← compl_union, ← image_union]
  congr 2
  ext x
  exact le_iff_lt_or_eq (a := ‖x.2‖)

/-- **The complement of the core** is the interior of the manifold. -/
theorem nonempty_homeomorph_compl_core [T2Space N] (h : IsCoreTube T p q k₁ k₂ incl tube)
    (hk : k₁ * p + k₂ * q = 1) :
    Nonempty (↥(range (T.torus 0))ᶜ ≃ₜ ↥(coreCircle tube)ᶜ) := by
  obtain ⟨e⟩ := Knot.OpenTube.nonempty_homeomorph_compl_core h.isOpenEmbedding
  have hc : coreCircle tube = tube '' {x | x.2 = 0} :=
    Subset.antisymm (range_subset_iff.2 fun z => ⟨(z, 0), rfl, rfl⟩)
      (by rintro _ ⟨⟨z, w⟩, rfl, rfl⟩; exact ⟨z, rfl⟩)
  exact ⟨((h.isClosedEmbedding.isEmbedding.homeomorphImage _).trans
    (Homeomorph.setCongr (h.compl_closedTube hk).symm)).trans
      (e.symm.trans (Homeomorph.setCongr (congrArg compl hc.symm)))⟩

/-- **The complement of the core is irreducible** when the manifold is. -/
theorem isIrreducible_compl_core [T2Space M] [T2Space N]
    (h : IsCoreTube T p q k₁ k₂ incl tube) (hk : k₁ * p + k₂ * q = 1)
    (hirr : Manifold3.IsIrreducible M) : Manifold3.IsIrreducible ↥(coreCircle tube)ᶜ := by
  obtain ⟨e⟩ := h.nonempty_homeomorph_compl_core hk
  intro c hc
  have hb : (𝓡∂ 3).IsBoundaryPoint (T.torus 0 (1, 1)) := by
    show _ ∈ (𝓡∂ 3).boundary M
    rw [← T.iUnion_range]
    exact mem_iUnion.2 ⟨0, mem_range_self _⟩
  obtain ⟨f, hf, hfo, hfS⟩ := exists_ball_of_bicollar_compl_of_isBoundaryPoint (𝓡∂ 3) hirr
    (isPreconnected_range (T.isEmbedding 0).continuous) (mem_range_self _) hb
    (e.symm.isOpenEmbedding.comp hc)
  refine ⟨e ∘ f, e.isEmbedding.comp hf, ?_, ?_⟩
  · rw [image_comp]
    exact e.isOpenMap _ hfo
  · rw [image_comp, hfS, ← range_comp]
    exact congrArg range (funext fun x => e.apply_symm_apply _)

/-- **The space is the filling** along the curve, traversed either way. -/
theorem isDehnFilling [T2Space M] [SecondCountableTopology M] [CompactSpace M] [T2Space N]
    (h : IsCoreTube T p q k₁ k₂ incl tube) (hk : k₁ * p + k₂ * q = 1) {ε : ℤ}
    (hε : ε = 1 ∨ ε = -1) :
    Manifold3.IsDehnFilling M (fun _ : Unit => range (T.torus 0))
      (fun _ => T.curve 0 (ε * p) (ε * q)) N := by
  obtain ⟨c, hc, hcu⟩ : ∃ c : ℂ ≃ₜ ℂ, (∀ w, ‖c w‖ = ‖w‖) ∧
      ∀ u : Circle, c u = ((u ^ ε : Circle) : ℂ) := by
    rcases hε with rfl | rfl
    · exact ⟨Homeomorph.refl ℂ, fun _ => rfl, fun u => by simp⟩
    · exact ⟨Complex.conjCLE.toHomeomorph, Complex.norm_conj,
        fun u => by simpa using (Circle.coe_inv_eq_conj u).symm⟩
  let g : closedBall (0 : ℂ) 1 × Circle → N := fun x => tube (x.2, c (x.1 : ℂ))
  have hgc : Continuous g := h.isOpenEmbedding.continuous.comp
    (continuous_snd.prodMk (c.continuous.comp (continuous_subtype_val.comp continuous_fst)))
  have hgi : Function.Injective g := fun x y e => by
    obtain ⟨e₁, e₂⟩ := Prod.ext_iff.1 (h.isOpenEmbedding.injective e)
    exact Prod.ext (Subtype.ext (c.injective e₂)) e₁
  have hgS : ∀ {P : ℝ → Prop} (_ : ∀ r, P r → r ≤ 1),
      g '' {x | P ‖(x.1 : ℂ)‖} = tube '' {x | P ‖x.2‖} := by
    intro P hP
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨_, by simpa [hc] using hx, rfl⟩
    · rintro ⟨⟨z, w⟩, hw, rfl⟩
      have hn : ‖c.symm w‖ = ‖w‖ := by rw [← hc, c.apply_symm_apply]
      exact ⟨(⟨c.symm w, mem_closedBall_zero_iff.2 (hn.trans_le (hP _ hw))⟩, z),
        show P ‖c.symm w‖ by rwa [hn], congrArg (fun v => tube (z, v)) (c.apply_symm_apply w)⟩
  have hbd : g '' {x | ‖(x.1 : ℂ)‖ = 1} = incl '' range (T.torus 0) := by
    rw [hgS (P := fun r => r = 1) fun r hr => le_of_eq hr, h.image_unit hk]
  have hrg : range g = tube '' {x | ‖x.2‖ ≤ 1} := by
    rw [← hgS (P := fun r => r ≤ 1) fun r hr => hr, ← image_univ]
    exact congrArg (g '' ·) (eq_univ_of_forall (s := {x : closedBall (0 : ℂ) 1 × Circle |
      ‖(x.1 : ℂ)‖ ≤ 1}) fun x => mem_closedBall_zero_iff.1 x.1.2).symm
  refine IsDehnFillingGluing.isDehnFilling (j := incl) (g := fun _ => g)
    ⟨h.isClosedEmbedding, fun _ => hgc.isClosedEmbedding hgi, fun i k hik =>
      absurd (Subsingleton.elim i k) hik, eq_univ_of_forall fun y => ?_, fun _ => ?_,
      fun _ => hbd, fun _ u => ?_⟩
    (TopManifold.isTopologicalManifold_of_forall_exists_chart fun x =>
      ⟨chartAt (EuclideanHalfSpace 3) x, mem_chart_source _ x⟩) fun _ => ?_
  · by_cases hy : y ∈ tube '' {x | ‖x.2‖ < 1}
    · refine Or.inr (mem_iUnion.2 ⟨(), ?_⟩)
      rw [hrg]
      exact image_mono (s := {x : Circle × ℂ | ‖x.2‖ < 1}) (fun x hx => le_of_lt (α := ℝ) hx) hy
    · exact Or.inl (h.range_incl.superset hy)
  · refine Subset.antisymm ?_ fun y hy => ⟨image_subset_range _ _ hy,
      image_subset_range _ _ (hbd.superset hy)⟩
    rintro y ⟨hy, hy'⟩
    rw [← hbd]
    obtain ⟨x, rfl⟩ := hy'
    refine mem_image_of_mem g (le_antisymm (mem_closedBall_zero_iff.1 x.1.2) ?_)
    exact not_lt.1 fun hlt => h.notMem_range (x := (x.2, c (x.1 : ℂ))) (by rwa [hc]) hy
  · show tube (1, c (u : ℂ)) = _
    rw [hcu, h.tube_torus]
    simp [BoundaryTori.curve, ← zpow_mul]
  · exact ⟨T.torus 0 (1, 1), T.boundary_eq_range.superset (mem_range_self _),
      (T.connectedComponentIn_eq (mem_range_self _)).symm⟩

end IsCoreTube

end Canon.SpherePair

end
