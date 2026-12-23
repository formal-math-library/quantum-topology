/-
Two mapping cylinders of one diffeomorphism are diffeomorphic.
-/
import Canon.Lemmas.CGP.CylinderSupport
import Canon.Lemmas.CGP.CylinderFigure
import Canon.Lemmas.CGP.DiffeomorphicEquivalence
import Canon.Lemmas.Manifold.Orientation.Diffeomorph
import Canon.Lemmas.AlgebraicTopology.RelativeMap

/-!
# Uniqueness of mapping cylinders

`CGP.DecoratedCobordism.IsMappingCylinder f M` is a relation between a diffeomorphism `f` of
decorated surfaces and a decorated cobordism `M`.  Two decorated cobordisms related to the same
`f` are diffeomorphic as decorated cobordisms: if `ψ` and `ψ'` identify them with the cylinder,
then `ψ'⁻¹ ∘ ψ` preserves the orientation, the collars near the boundary, the vertical ribbons
and the classes.

## Main results

* `CGP.verticalFigure_map`: the image of the figure of the vertical ribbons under a map.
* `CGP.IsCylinderMap.isBordismEquiv`: two bordisms identified with one cylinder are equivalent.
* `CGP.DecoratedCobordism.isDiffeomorphic_of_isCylinderMap`: two decorated cobordisms
  identified with one cylinder, with vertical ribbons, equal weights and corresponding classes,
  are diffeomorphic.
* `CGP.DecoratedCobordism.IsMappingCylinder.isDiffeomorphic`: two mapping cylinders of one
  diffeomorphism are diffeomorphic.
-/

open scoped Manifold ContDiff
open AlgebraicTopology BordismB QuantumGroup.UnrolledSl2 Set

namespace CGP

variable {r : ℕ}

/-- The image under a map `Ψ` of the figure of the vertical ribbons in a 3-manifold parametrised
as a cylinder by `j` is the figure of the vertical ribbons for the parametrisation `Ψ ∘ j`,
when `Ψ` and `j` are differentiable at the points of the ribbons. -/
theorem verticalFigure_map (S : DecoratedSurface r) {X Y : Type} [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace (2 + 1)) X] [TopologicalSpace Y]
    [ChartedSpace (EuclideanHalfSpace (2 + 1)) Y] (j : ℝ → S.surface.carrier → X) (Ψ : X → Y)
    (hΨ : ∀ p ∈ S.marks, ∀ t ∈ Ioo (0 : ℝ) 1,
      MDifferentiableAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) Ψ (j t p.pt))
    (hj₁ : ∀ p ∈ S.marks, ∀ t ∈ Ioo (0 : ℝ) 1,
      MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) (fun s => j s p.pt) t)
    (hj₂ : ∀ p ∈ S.marks, ∀ t ∈ Ioo (0 : ℝ) 1,
      MDifferentiableAt (𝓡 2) (𝓡∂ (2 + 1)) (j t) p.pt) :
    (verticalFigure S j).map Ψ = verticalFigure S (fun t x => Ψ (j t x)) := by
  have key : ∀ p ∈ S.marks, ∀ t ∈ Ioo (0 : ℝ) 1, ∀ a b c : ℝ,
      (⟨Ψ (j t p.pt),
        mfderiv (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) Ψ (j t p.pt)
          ((a * if p.positive then 1 else -1) •
            mfderiv 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) (fun s => j s p.pt) t 1),
        mfderiv (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) Ψ (j t p.pt)
          (b • mfderiv (𝓡 2) (𝓡∂ (2 + 1)) (j t) p.pt (-p.vec) +
            c • mfderiv 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) (fun s => j s p.pt) t 1),
        p.colour⟩ :
        Σ x : Y, TangentSpace (𝓡∂ (2 + 1)) x × TangentSpace (𝓡∂ (2 + 1)) x × WeightModuleB r) =
      ⟨Ψ (j t p.pt),
        (a * if p.positive then 1 else -1) •
          mfderiv 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) (fun s => Ψ (j s p.pt)) t 1,
        b • mfderiv (𝓡 2) (𝓡∂ (2 + 1)) (fun x => Ψ (j t x)) p.pt (-p.vec) +
          c • mfderiv 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) (fun s => Ψ (j s p.pt)) t 1,
        p.colour⟩ := by
    intro p hp t ht a b c
    have h1 : mfderiv 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) (fun s => Ψ (j s p.pt)) t =
        (mfderiv (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) Ψ (j t p.pt)).comp
          (mfderiv 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) (fun s => j s p.pt) t) :=
      mfderiv_comp t (hΨ p hp t ht) (hj₁ p hp t ht)
    have h2 : mfderiv (𝓡 2) (𝓡∂ (2 + 1)) (fun x => Ψ (j t x)) p.pt =
        (mfderiv (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) Ψ (j t p.pt)).comp
          (mfderiv (𝓡 2) (𝓡∂ (2 + 1)) (j t) p.pt) :=
      mfderiv_comp p.pt (hΨ p hp t ht) (hj₂ p hp t ht)
    refine MarkDiscs.figurePoint_ext rfl ?_ ?_ _
    · rw [h1, map_smul]
      rfl
    · rw [h1, h2, map_add, map_smul, map_smul]
      rfl
  refine Prod.ext ?_ (image_empty _)
  ext z
  constructor
  · rintro ⟨_, ⟨p, hp, t, ht, a, ha, b, hb, c, rfl⟩, rfl⟩
    exact ⟨p, hp, t, ht, a, ha, b, hb, c, (key p hp t ht a b c)⟩
  · rintro ⟨p, hp, t, ht, a, ha, b, hb, c, rfl⟩
    exact ⟨_, ⟨p, hp, t, ht, a, ha, b, hb, c, rfl⟩, key p hp t ht a b c⟩

/-- Two bordisms identified with one cylinder, with its incoming end read through one map, are
equivalent: the composite of one identification with the inverse of the other preserves the
orientation and carries the collars of the first to the collars of the second near the
boundary. -/
theorem IsCylinderMap.isBordismEquiv {m : ℕ} {M N : ClosedOrientedManifold m} {W W' : BordismB M N}
    {f : M.carrier → N.carrier}
    {ψ : W.carrier ≃ₘ^∞⟮𝓡∂ (m + 1), (𝓡∂ 1).prod (𝓡 m)⟯ (Icc (0 : ℝ) 1 × N.carrier)}
    {ψ' : W'.carrier ≃ₘ^∞⟮𝓡∂ (m + 1), (𝓡∂ 1).prod (𝓡 m)⟯ (Icc (0 : ℝ) 1 × N.carrier)}
    (h : IsCylinderMap W f ψ) (h' : IsCylinderMap W' f ψ') :
    IsBordismEquiv W W' (ψ.trans ψ'.symm) := by
  obtain ⟨ho, ε, hε, hin, hout⟩ := h
  obtain ⟨ho', ε', hε', hin', hout'⟩ := h'
  refine ⟨Manifold.Orientation.Preserves.diffeomorph_trans ho ho'.diffeomorph_symm,
    ⟨min ε ε', lt_min hε hε', fun p hp => ?_⟩, ⟨min ε ε', lt_min hε hε', fun p hp => ?_⟩⟩
  · have h1 := hin p (hp.trans_le (min_le_left _ _))
    have h2 := hin' p (hp.trans_le (min_le_right _ _))
    change ψ'.symm (ψ (W.inCollar p)) = W'.inCollar p
    refine ψ'.injective ((ψ'.apply_symm_apply _).trans ?_)
    exact Prod.ext (Subtype.ext (h1.1.trans h2.1.symm)) (h1.2.trans h2.2.symm)
  · have h1 := hout p (hp.trans_le (min_le_left _ _))
    have h2 := hout' p (hp.trans_le (min_le_right _ _))
    change ψ'.symm (ψ (W.outCollar p)) = W'.outCollar p
    refine ψ'.injective ((ψ'.apply_symm_apply _).trans ?_)
    exact Prod.ext (Subtype.ext (h1.1.trans h2.1.symm)) (h1.2.trans h2.2.symm)

/-- The point at a height strictly between `0` and `1` of the product of the unit interval and
a surface depends smoothly on the height and on the point of the surface. -/
theorem contMDiffAt_projIcc_prodMk {N : Type} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) N] {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) (x : N) :
    ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 2)) ((𝓡∂ 1).prod (𝓡 2)) ∞
      (fun p : ℝ × N => (projIcc (0 : ℝ) 1 zero_le_one p.1, p.2)) (t, x) := by
  have h1 : ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 2)) ((𝓡∂ 1).prod (𝓡 2)) ∞
      (fun p : ℝ × N => (projIcc (0 : ℝ) 1 zero_le_one p.1, p.2))
      (Ioo (0 : ℝ) 1 ×ˢ univ) := by
    refine ContMDiffOn.prodMk ?_ contMDiffOn_snd
    exact (contMDiffOn_projIcc (x := (0 : ℝ)) (y := 1)).comp contMDiffOn_fst
      fun p hp => Ioo_subset_Icc_self hp.1
  exact h1.contMDiffAt ((isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨ht, mem_univ _⟩)

namespace DecoratedCobordism

variable [NeZero r] {S S' : DecoratedSurface r}

/-- Two decorated cobordisms identified with one cylinder, with its incoming end read through
one map, whose graphs are formed by the vertical ribbons and whose weights are equal, are
diffeomorphic as soon as the restriction of `ψ'⁻¹ ∘ ψ` to the complements of the graphs pulls
the class of the second back to the class of the first: `ψ'⁻¹ ∘ ψ` preserves the orientation,
the collars near the boundary and the graph of vertical ribbons, and it carries the complement
of the first graph into the complement of the second, base points to base points. -/
theorem isDiffeomorphic_of_isCylinderMap {M M' : DecoratedCobordism S S'}
    {f : S.surface.carrier → S'.surface.carrier}
    {ψ : M.toBordismB.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), (𝓡∂ 1).prod (𝓡 2)⟯
      (Icc (0 : ℝ) 1 × S'.surface.carrier)}
    {ψ' : M'.toBordismB.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), (𝓡∂ 1).prod (𝓡 2)⟯
      (Icc (0 : ℝ) 1 × S'.surface.carrier)}
    (hψ : IsCylinderMap M.toBordismB f ψ) (hψ' : IsCylinderMap M'.toBordismB f ψ')
    (hfig : M.graph.figure =
      verticalFigure S' (fun t x => ψ.symm (projIcc (0 : ℝ) 1 zero_le_one t, x)))
    (hfig' : M'.graph.figure =
      verticalFigure S' (fun t x => ψ'.symm (projIcc (0 : ℝ) 1 zero_le_one t, x)))
    (hw : M.weight = M'.weight)
    (hclass : ∀ (ι₀ : C(↥(M.graph.support)ᶜ, ↥(M'.graph.support)ᶜ))
      (hι₀ : MapsTo ι₀ M.graph.basePoints M'.graph.basePoints),
      (∀ x, (ι₀ x : M'.toBordismB.carrier) = ψ'.symm (ψ x)) →
      relativeCohomology.map ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1 ι₀ hι₀
        M'.cohomologyClass = M.cohomologyClass) :
    M.IsDiffeomorphic M' := by
  have hΨ : ∀ x, ψ' (ψ'.symm (ψ x)) = ψ x := fun x => ψ'.apply_symm_apply _
  have hin : ∀ y, ψ'.symm (ψ (M.toBordismB.inEnd y)) = M'.toBordismB.inEnd y := by
    intro y
    exact ψ'.injective ((hΨ _).trans ((hψ.apply_inEnd_eq y).trans (hψ'.apply_inEnd_eq y).symm))
  have hout : ∀ y, ψ'.symm (ψ (M.toBordismB.outEnd y)) = M'.toBordismB.outEnd y := by
    intro y
    exact ψ'.injective
      ((hΨ _).trans ((hψ.apply_outEnd_eq y).trans (hψ'.apply_outEnd_eq y).symm))
  have hinj : Function.Injective fun x => ψ'.symm (ψ x) := ψ'.symm.injective.comp ψ.injective
  have hsupp : ∀ x, ψ'.symm (ψ x) ∈ M'.graph.support ↔ x ∈ M.graph.support := by
    intro x
    rw [support_eq_of_figure_eq_verticalFigure hfig,
      support_eq_of_figure_eq_verticalFigure hfig']
    refine or_congr (or_congr ?_ ?_) ?_
    · refine exists_congr fun p => and_congr_right fun _ => exists_congr fun t =>
        and_congr_right fun _ => ?_
      constructor
      · intro hx
        exact (ψ.symm_apply_apply x).symm.trans (congrArg ψ.symm (ψ'.symm.injective hx))
      · rintro rfl
        exact congrArg ψ'.symm (ψ.apply_symm_apply _)
    · constructor
      · rintro ⟨y, hy, hyx⟩
        exact ⟨y, hy, hinj ((hin y).trans hyx)⟩
      · rintro ⟨y, hy, rfl⟩
        exact ⟨y, hy, (hin y).symm⟩
    · constructor
      · rintro ⟨y, hy, hyx⟩
        exact ⟨y, hy, hinj ((hout y).trans hyx)⟩
      · rintro ⟨y, hy, rfl⟩
        exact ⟨y, hy, (hout y).symm⟩
  refine ⟨ψ.trans ψ'.symm, hψ.isBordismEquiv hψ', ManifoldFigure.IsSame.of_eq (Eq.symm ?_), ?_,
    hw⟩
  · rw [hfig', hfig, verticalFigure_map]
    · refine congrArg (verticalFigure S') (funext fun t => funext fun x => ?_)
      change ψ'.symm (projIcc (0 : ℝ) 1 zero_le_one t, x) =
        ψ'.symm (ψ (ψ.symm (projIcc (0 : ℝ) 1 zero_le_one t, x)))
      rw [Diffeomorph.apply_symm_apply]
    · intro p _ t _
      exact (ψ.trans ψ'.symm).mdifferentiable (by simp) _
    · intro p _ t ht
      have h1 : ContMDiffAt 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod (𝓡 2)) ∞ (fun s : ℝ => (s, p.pt)) t :=
        contMDiffAt_id.prodMk contMDiffAt_const
      have h2 := ContMDiffAt.comp t (contMDiffAt_projIcc_prodMk ht p.pt) h1
      have h3 := ContMDiffAt.comp t ψ.symm.contMDiff.contMDiffAt h2
      exact h3.mdifferentiableAt (by simp)
    · intro p _ t ht
      have h1 : ContMDiffAt (𝓡 2) (𝓘(ℝ, ℝ).prod (𝓡 2)) ∞
          (fun x : S'.surface.carrier => (t, x)) p.pt :=
        contMDiffAt_const.prodMk contMDiffAt_id
      have h2 := ContMDiffAt.comp p.pt (contMDiffAt_projIcc_prodMk ht p.pt) h1
      have h3 := ContMDiffAt.comp p.pt ψ.symm.contMDiff.contMDiffAt h2
      exact h3.mdifferentiableAt (by simp)
  · let ι₀ : C(↥(M.graph.support)ᶜ, ↥(M'.graph.support)ᶜ) :=
      ⟨fun x => ⟨ψ'.symm (ψ x), fun hx => x.2 ((hsupp x).1 hx)⟩,
        ((ψ'.symm.continuous.comp ψ.continuous).comp continuous_subtype_val).subtype_mk _⟩
    have hι₀ : MapsTo ι₀ M.graph.basePoints M'.graph.basePoints := by
      rintro x (⟨y, hy, hyx⟩ | ⟨y, hy, hyx⟩)
      · exact Or.inl ⟨y, hy, (hin y).symm.trans (congrArg (fun z => ψ'.symm (ψ z)) hyx)⟩
      · exact Or.inr ⟨y, hy, (hout y).symm.trans (congrArg (fun z => ψ'.symm (ψ z)) hyx)⟩
    exact ⟨ι₀, hι₀, fun x => rfl, hclass ι₀ hι₀ fun x => rfl⟩

/-- **Uniqueness of mapping cylinders.**  Two mapping cylinders of one diffeomorphism of
decorated surfaces are diffeomorphic decorated cobordisms: if `ψ` and `ψ'` identify them with
the cylinder, then `ψ'⁻¹ ∘ ψ` preserves the orientation, the collars near the boundary, the
graph of vertical ribbons and the class, and the two weights are `0`. -/
theorem IsMappingCylinder.isDiffeomorphic
    {f : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S'.surface.carrier} {M M' : DecoratedCobordism S S'}
    (h : M.IsMappingCylinder f) (h' : M'.IsMappingCylinder f) : M.IsDiffeomorphic M' := by
  obtain ⟨ψ, hψ, hfig, ⟨ι, hι, hιv, hιc⟩, hw⟩ := h
  obtain ⟨ψ', hψ', hfig', ⟨ι', hι', hιv', hιc'⟩, hw'⟩ := h'
  refine isDiffeomorphic_of_isCylinderMap hψ hψ' hfig hfig' (hw.trans hw'.symm)
    fun ι₀ hι₀ hv => ?_
  have hcomp : MapsTo (ι'.comp ι₀) M.graph.basePoints (Subtype.val ⁻¹' range S'.base) :=
    hι'.comp hι₀
  have heq : ι'.comp ι₀ = ι := ContinuousMap.ext fun x => Subtype.ext <| by
    have h1 : ψ' (ι₀ x : M'.toBordismB.carrier) = ψ x := by
      rw [hv x, Diffeomorph.apply_symm_apply]
    exact (hιv' _).trans ((congrArg Prod.snd h1).trans (hιv x).symm)
  rw [← hιc', ← hιc, relativeCohomology.map_map ℤ _ 1 ι' ι₀ hι' hι₀ _ hcomp,
    relativeCohomology.map_congr ℤ _ 1 hcomp hι heq]

end DecoratedCobordism

end CGP
