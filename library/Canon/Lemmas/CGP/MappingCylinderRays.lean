/-
A diffeomorphism which has a mapping cylinder carries the rays of the marked points alike.
-/
import Canon.Lemmas.CGP.CylinderEndFigure
import Canon.Lemmas.CGP.CylinderNecessary
import Canon.Lemmas.CGP.CylinderUnique

/-!
# Tangent rays of the marked points and mapping cylinders

The graph of a mapping cylinder of `f` is, near the incoming end, framed by minus the vectors of
the marked points of the first surface, and everywhere by the vertical lifts of minus the vectors
of the marked points of the second one.  So `f` carries the vector of every marked point to a
positive multiple of the vector at its image.

## Main results

* `CGP.DecoratedCobordism.IsMappingCylinder.exists_mfderiv_vec_eq_smul`: the statement.
-/

open scoped Manifold ContDiff Topology
open BordismB RibbonGraphB QuantumGroup.UnrolledSl2 Set Filter

noncomputable section

namespace CGP.DecoratedCobordism

/-- A diffeomorphism which has a mapping cylinder carries the tangent vector of a marked point to
a positive multiple of the tangent vector of the marked point at its image. -/
theorem IsMappingCylinder.exists_mfderiv_vec_eq_smul {r : ℕ} [NeZero r] {S S' : DecoratedSurface r}
    {f : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S'.surface.carrier} {M : DecoratedCobordism S S'}
    (hM : M.IsMappingCylinder f) {p : MarkedPoint r S.surface} (hp : p ∈ S.marks)
    {q : MarkedPoint r S'.surface} (hq : q ∈ S'.marks) (hfp : f p.pt = q.pt) :
    ∃ α : ℝ, 0 < α ∧ (mfderiv (𝓡 2) (𝓡 2) f p.pt p.vec : EuclideanSpace ℝ (Fin 2)) =
      α • (q.vec : EuclideanSpace ℝ (Fin 2)) := by
  obtain ⟨ψ, hψ, hfigM, -⟩ := hM
  obtain ⟨-, ε, hε, hin, -⟩ := hψ
  set T := M.graph
  obtain ⟨a, ha, h, -, -, g, k, U, δ, hU, haU, hδ, -, hk01, hk0, hga, hgd, hprod⟩ :=
    T.marks_bottom p hp
  obtain ⟨b, hb, hs⟩ := T.diagram.boundary_covered false a ha
  obtain ⟨top, a', ha', -, -, hend⟩ := T.diagram.free_end b hb
  have hs' : T.diagram.strand b.1 (level b.2) = (a.1.1, a.1.2, 0) := hs
  have htop : top = false := by
    cases top
    · rfl
    · have h1 := hend.1
      rw [hs'] at h1
      have := congrArg (fun z : ℝ × ℝ × ℝ => z.2.2) h1
      simp [level] at this
  subst htop
  have hpos' : a'.1 = a.1 := by
    have h1 := hend.1
    rw [hs'] at h1
    exact Prod.ext (congrArg (fun z : ℝ × ℝ × ℝ => z.1) h1).symm
      (congrArg (fun z : ℝ × ℝ × ℝ => z.2.1) h1).symm
  rw [T.bottom.position_injective a' ha' a ha hpos'] at hend
  have hcube : ∀ s ∈ Ioo (0 : ℝ) 1, T.diagram.strand b.1 s ∈ openCube := fun s hs =>
    T.diagram.strand_mem_openCube b.1 s (Ioo_subset_Icc_self hs) (fun e' _ he' => by
      cases e' <;> simp [level] at he' <;> linarith [hs.1, hs.2])
  have hnhd : ∀ s ∈ Ioo (0 : ℝ) 1, T.diagram.strand b.1 s ∈ T.nhd := fun s hs =>
    T.support_subset_nhd
      ⟨Or.inl (mem_iUnion.2 ⟨b.1, ⟨s, Ioo_subset_Icc_self hs, rfl⟩⟩), hcube s hs⟩
  -- the chart, read in the cylinder of the target
  let J : M.toBordismB.carrier → (cylinder S'.surface).carrier :=
    fun x => (cylinderDiffeomorph S'.surface).symm (ψ x)
  have hJ : ContMDiff (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ∞ J :=
    (cylinderDiffeomorph S'.surface).symm.contMDiff.comp ψ.contMDiff
  have hJψ : ∀ t x, J (ψ.symm (projIcc (0 : ℝ) 1 zero_le_one t, x)) =
      cylinderPoint S'.surface t x := fun t x =>
    congrArg (cylinderDiffeomorph S'.surface).symm (ψ.apply_symm_apply _)
  -- the figure along the ribbon
  have hfig : ∀ s ∈ Ioo (0 : ℝ) 1, ∃ p' ∈ S'.marks, ∃ t ∈ Ioo (0 : ℝ) 1, ∃ b₁ > (0 : ℝ),
      ∃ c₁ : ℝ, J (T.chart h (T.diagram.strand b.1 s)) = cylinderPoint S'.surface t p'.pt ∧
        (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (J ∘ T.chart h) (T.diagram.strand b.1 s)
            (T.diagram.framing b.1 s) : EuclideanSpace ℝ (Fin (2 + 1))) =
          b₁ • mfderiv (𝓡 2) (𝓡∂ (2 + 1)) (cylinderPoint S'.surface t) p'.pt (-p'.vec) +
            c₁ • mfderiv 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) (fun s => cylinderPoint S'.surface s p'.pt) t 1 := by
    intro s hs
    have hz : (⟨T.chart h (T.diagram.strand b.1 s),
        (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (T.chart h) (T.diagram.strand b.1 s)
          ((1 * outward (T.diagram.graph.dir b.1)) • deriv (T.diagram.strand b.1) s),
        mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (T.chart h) (T.diagram.strand b.1 s)
          ((1 : ℝ) • T.diagram.framing b.1 s + (0 : ℝ) • deriv (T.diagram.strand b.1) s),
        T.diagram.colouring.ribbon b.1)⟩ :
        Σ x : M.toBordismB.carrier,
          TangentSpace (𝓡∂ (2 + 1)) x × TangentSpace (𝓡∂ (2 + 1)) x × WeightModuleB r) ∈
        T.figure.1 := by
      show _ ∈ (⨆ h', ManifoldFigure.ofChart (T.chart h')
        ({z ∈ T.diagram.figure.1 | z.1 ∈ openCube}, T.diagram.figure.2)).1
      rw [Prod.fst_iSup, Set.iSup_eq_iUnion, mem_iUnion]
      exact ⟨h, (T.diagram.strand b.1 s, _, _, _),
        ⟨⟨b.1, s, Ioo_subset_Icc_self hs, 1, one_pos, 1, one_pos, 0, rfl⟩, hcube s hs⟩, rfl⟩
    rw [hfigM] at hz
    obtain ⟨p', hp', t, ht, a₁, -, b₁, hb₁, c₁, hz⟩ := hz
    obtain ⟨h1, -, h3, -⟩ := figurePoint_inj hz
    rw [one_smul, zero_smul, add_zero] at h3
    refine ⟨p', hp', t, ht, b₁, hb₁, c₁, (congrArg J h1).trans (hJψ t p'.pt), ?_⟩
    have hch : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (T.chart h)
        (T.diagram.strand b.1 s) :=
      ((T.contMDiffOn_chart h).contMDiffAt (T.isOpen_nhd.mem_nhds (hnhd s hs))).mdifferentiableAt
        (by simp)
    have hj₁ : MDifferentiableAt (𝓡 2) (𝓡∂ (2 + 1))
        (fun x => ψ.symm (projIcc (0 : ℝ) 1 zero_le_one t, x)) p'.pt :=
      (ψ.symm.contMDiff.comp (contMDiff_const.prodMk contMDiff_id)).mdifferentiable (by simp) _
    have hj₂ : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1))
        (fun s => ψ.symm (projIcc (0 : ℝ) 1 zero_le_one s, p'.pt)) t :=
      ((ψ.symm.contMDiff.contMDiffAt).comp t ((contMDiffAt_projIcc_prodMk ht p'.pt).comp t
        (contMDiffAt_id.prodMk contMDiffAt_const))).mdifferentiableAt (by simp)
    rw [mfderiv_comp _ (hJ.mdifferentiable (by simp) _) hch,
      ← show J ∘ (fun x => ψ.symm (projIcc (0 : ℝ) 1 zero_le_one t, x)) =
        cylinderPoint S'.surface t from funext fun x => hJψ t x,
      ← show J ∘ (fun s => ψ.symm (projIcc (0 : ℝ) 1 zero_le_one s, p'.pt)) =
        fun s => cylinderPoint S'.surface s p'.pt from funext fun s => hJψ s p'.pt,
      mfderiv_comp _ (hJ.mdifferentiable (by simp) _) hj₁,
      mfderiv_comp _ (hJ.mdifferentiable (by simp) _) hj₂]
    have key : ∀ {x y : M.toBordismB.carrier} (w w' : EuclideanSpace ℝ (Fin (2 + 1))), x = y →
        w = w' → (mfderiv (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) J x w : EuclideanSpace ℝ (Fin (2 + 1))) =
          mfderiv (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) J y w' := by
      rintro x y w w' rfl rfl
      rfl
    refine (key _ _ h1 h3).trans ?_
    exact (map_add _ _ _).trans (congrArg₂ (· + ·) (map_smul _ _ _) (map_smul _ _ _))
  -- near the end the ribbon runs over `q`
  have hprod' : ∀ w ∈ U, ∀ u ∈ Ioo (0 : ℝ) (min δ ε), (w.1, w.2, k u) ∈ T.nhd ∧
      (J ∘ T.chart h) (w.1, w.2, k u) =
        cylinderPoint S'.surface (collarProfile u) (f (g w)) := by
    intro w hw u hu
    obtain ⟨h1, h2⟩ := hprod w hw u ⟨hu.1, hu.2.trans_le (min_le_left _ _)⟩
    refine ⟨h1, ?_⟩
    have hcoord : (Manifold.halfLineMk u).1 0 = u :=
      Manifold.halfLineCoord_mk_of_nonneg hu.1.le
    obtain ⟨h3, h4⟩ := hin (Manifold.halfLineMk u, g w)
      (by rw [hcoord]; exact hu.2.trans_le (min_le_right _ _))
    change J (T.chart h (w.1, w.2, k u)) = _
    rw [h2, ← hJψ]
    refine congrArg J (ψ.injective (Prod.ext (Subtype.ext ?_) ?_))
    · refine Eq.trans ?_ (congrArg (fun z => ((z.1 : Icc (0 : ℝ) 1) : ℝ))
        (ψ.apply_symm_apply _)).symm
      refine h3.trans ?_
      rw [hcoord, projIcc_of_mem zero_le_one]
      · rfl
      · unfold collarProfile
        exact ⟨div_nonneg hu.1.le (by linarith [hu.1]),
          (div_le_one (by linarith [hu.1])).2 (by linarith [hu.1])⟩
    · exact h4.trans (congrArg Prod.snd (ψ.apply_symm_apply
        (projIcc (0 : ℝ) 1 zero_le_one (collarProfile u), f (g w)))).symm
  have hδ' : 0 < min δ ε := lt_min hδ hε
  have hk' : ∀ u ∈ Ioo (0 : ℝ) (min δ ε), 0 < k u := fun u hu =>
    (hk01 u ⟨hu.1, hu.2.trans_le (min_le_left _ _)⟩).1
  have hγ := (T.diagram.strand_contDiff b.1).continuous
  have hproj : ∀ s ∈ Ioo (0 : ℝ) 1,
      cylinderProj S'.surface (J (T.chart h (T.diagram.strand b.1 s))) = q.pt := by
    obtain ⟨η, hη, hvert⟩ := exists_vertical_of_isVerticalEnd hend
    have hτ₁' : η / 2 ∈ Ioo (0 : ℝ) 1 := ⟨half_pos hη.1, (half_lt_self hη.1).trans_le hη.2⟩
    obtain ⟨u, hu, -, τ, hτ, hτk⟩ :=
      exists_endParam_eq hγ hend (fun s hs => (hcube s hs).2.1) hδ' hk' hk0 hτ₁' one_pos
    have hs₀ : endParam b.2 τ ∈ Ioo (0 : ℝ) 1 :=
      endParam_mem_Ioo _ ⟨hτ.1, hτ.2.trans hτ₁'.2⟩
    have hγτ : T.diagram.strand b.1 (endParam b.2 τ) = (a.1.1, a.1.2, k u) := by
      rw [(hvert τ ⟨hτ.1.le, hτ.2.trans (half_lt_self hη.1)⟩).1, hτk]
    intro s hs
    refine (IsPreconnected.constant_of_mapsTo
      (f := fun s => cylinderProj S'.surface (J (T.chart h (T.diagram.strand b.1 s))))
      (T := MarkedPoint.pt '' S'.marks) isPreconnected_Ioo
      (S'.finite_marks.image _).isDiscrete
      (((continuous_cylinderProj S'.surface).comp hJ.continuous).comp_continuousOn
        ((T.contMDiffOn_chart h).continuousOn.comp hγ.continuousOn hnhd))
      (fun s' hs' => ?_) hs hs₀).trans ?_
    · obtain ⟨p', hp', t, -, -, -, -, hpt, -⟩ := hfig s' hs'
      exact ⟨p', hp', ((congrArg (cylinderProj S'.surface) hpt).trans
        (cylinderProj_cylinderPoint _ _ _)).symm⟩
    · change cylinderProj S'.surface ((J ∘ T.chart h) (T.diagram.strand b.1 (endParam b.2 τ))) = _
      rw [hγτ, (hprod' a.1 haU u hu).2, cylinderProj_cylinderPoint, hga, hfp]
  have hfig' : ∀ s ∈ Ioo (0 : ℝ) 1, ∃ t ∈ Ioo (0 : ℝ) 1, ∃ b₁ > (0 : ℝ), ∃ c₁ : ℝ,
      (J ∘ T.chart h) (T.diagram.strand b.1 s) = cylinderPoint S'.surface t q.pt ∧
      (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (J ∘ T.chart h) (T.diagram.strand b.1 s)
          (T.diagram.framing b.1 s) : EuclideanSpace ℝ (Fin (2 + 1))) =
        b₁ • mfderiv (𝓡 2) (𝓡∂ (2 + 1)) (cylinderPoint S'.surface t) q.pt (-q.vec) +
          c₁ • mfderiv 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) (fun s => cylinderPoint S'.surface s q.pt) t 1 := by
    intro s hs
    obtain ⟨p', hp', t, ht, b₁, hb₁, c₁, h1, h2⟩ := hfig s hs
    have h3 : p'.pt = q.pt := by
      rw [← hproj s hs, h1, cylinderProj_cylinderPoint]
    obtain rfl : p' = q := S'.injOn_pt hp' hq h3
    exact ⟨t, ht, b₁, hb₁, c₁, h1, h2⟩
  have hgm : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) g a.1 := by
    by_contra hg
    rw [mfderiv_zero_of_not_mdifferentiableAt hg] at hgd
    exact neg_ne_zero.2 p.vec_ne_zero hgd.symm
  obtain ⟨β, hβ, hneg⟩ := exists_mfderiv_eq_smul_neg_of_vertical_image
    (F := S'.surface) (g := f ∘ g) hγ hend (fun s hs => (hcube s hs).2.1) T.isOpen_nhd
    (hJ.comp_contMDiffOn (T.contMDiffOn_chart h)) hδ' hk' hk0 hU haU
    ((f.mdifferentiable (by simp) _).comp a.1 hgm) hprod'
    (show (f ∘ g) a.1 = q.pt by rw [Function.comp_apply, hga, hfp]) q.vec hfig'
  rw [mfderiv_comp a.1 (f.mdifferentiable (by simp) _) hgm] at hneg
  refine ⟨β, hβ, ?_⟩
  have key : ∀ {x : S.surface.carrier} (w : EuclideanSpace ℝ (Fin 2)), x = p.pt →
      w = -(p.vec : EuclideanSpace ℝ (Fin 2)) →
      (mfderiv (𝓡 2) (𝓡 2) f x w : EuclideanSpace ℝ (Fin 2)) =
        -mfderiv (𝓡 2) (𝓡 2) f p.pt p.vec := by
    rintro x w rfl rfl
    exact map_neg _ _
  have h5 := (key _ hga hgd).symm.trans hneg
  exact neg_injective (h5.trans (smul_neg _ _))

end CGP.DecoratedCobordism
