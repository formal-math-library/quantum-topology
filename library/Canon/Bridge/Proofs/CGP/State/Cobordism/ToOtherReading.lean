/-
The image of a decorated cobordism reads it.
-/
import Canon.Bridge.Proofs.CGP.State.Cobordism.ToOther
import Canon.Bridge.Proofs.CGP.State.Reading
import Canon.Bridge.Proofs.CGP.State.ReadingInvariance

/-!
# The image of a decorated cobordism is a reading of it

The decorated cobordism of the other part of the library made from one of this library reads it through the
identity of the two copies of its bordism: its strands are the ribbons of the figure of the graph,
with bands on the side of the drawn normals, and its coupons are the squares of that figure.

## Main results

* `CGP.DecoratedCobordism.isFollowedBy_toOther`: the graph follows the graph.
* `CGP.DecoratedCobordism.isPlainReading_toOther`, `CGP.DecoratedCobordism.isReading_toOther`.
* `CGP.DecoratedCobordism.IsDiffeomorphic.toOther`: diffeomorphic images.
-/

open scoped Manifold ContDiff
open BordismB RibbonGraphB RibbonGraphB.Diagram QuantumGroup.UnrolledSl2 Set

noncomputable section

namespace CGP

attribute [local instance] Bridge.weightRibbon

variable {r : ℕ} [NeZero r] {S S' : DecoratedSurface r}

namespace CobordismGraph

variable {W : BordismB S.surface S'.surface} (T : CobordismGraph (S := S) (S' := S') W)

/-- The ribbons of a figure: those of the drawing in the open cube, through the embedding. -/
theorem figure_fst : T.figure.1 = ⋃ h, (ManifoldFigure.ofChart (T.chart h)
    ({z ∈ T.diagram.figure.1 | z.1 ∈ openCube}, T.diagram.figure.2)).1 := by
  show (⨆ h, ManifoldFigure.ofChart (T.chart h)
    ({z ∈ T.diagram.figure.1 | z.1 ∈ openCube}, T.diagram.figure.2)).1 = _
  rw [Prod.fst_iSup, Set.iSup_eq_iUnion]

/-- The squares of a figure: those of the drawing, through the embedding. -/
theorem figure_snd : T.figure.2 = ⋃ h, range fun c : Fin T.diagram.graph.coupons =>
    (T.chart h ∘ unitSquare.domRestrict (T.diagram.plaque c),
      CategoryTheory.Arrow.mk (T.diagram.colouring.coupon c)) := by
  show (⨆ h, ManifoldFigure.ofChart (T.chart h)
    ({z ∈ T.diagram.figure.1 | z.1 ∈ openCube}, T.diagram.figure.2)).2 = _
  rw [Prod.snd_iSup, Set.iSup_eq_iUnion]
  refine iUnion_congr fun h => ?_
  show (fun w => (T.chart h ∘ w.1, w.2)) '' (range fun c => (_, _)) = _
  rw [← range_comp]
  rfl

/-- A drawn point of a ribbon in the open cube gives a point of the figure. -/
theorem mem_figure_fst (h : T.nhd.Nonempty) (ρ : Fin T.diagram.graph.ribbons) {s : ℝ}
    (hs : T.diagram.graph.annular ρ = true ∨ s ∈ Icc (0 : ℝ) 1)
    (hcube : T.diagram.strand ρ s ∈ openCube) :
    (⟨T.chart h (T.diagram.strand ρ s),
      mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (T.chart h) (T.diagram.strand ρ s)
        (T.diagram.dirVel ρ s),
      mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (T.chart h) (T.diagram.strand ρ s)
        (T.diagram.framing ρ s),
      T.diagram.colouring.ribbon ρ⟩ : Σ x : W.carrier, TangentSpace (𝓡∂ (2 + 1)) x ×
        TangentSpace (𝓡∂ (2 + 1)) x × WeightModuleB r) ∈ T.figure.1 := by
  obtain ⟨u, hu, hp, hd, hf⟩ : ∃ u ∈ Icc (0 : ℝ) 1, T.diagram.strand ρ u = T.diagram.strand ρ s ∧
      deriv (T.diagram.strand ρ) u = deriv (T.diagram.strand ρ) s ∧
      T.diagram.framing ρ u = T.diagram.framing ρ s := by
    rcases hs with ha | hs
    · refine ⟨Int.fract s, ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩,
        T.diagram.strand_fract ha _, ?_, ?_⟩
      · have e := (T.diagram.annulus_deriv_periodic ha).sub_int_mul_eq ⌊s⌋ (x := s)
        rw [mul_one] at e
        exact e
      · have e := (T.diagram.annular_periodic ρ ha).2.sub_int_mul_eq ⌊s⌋ (x := s)
        rw [mul_one] at e
        exact e
    · exact ⟨s, hs, rfl, rfl, rfl⟩
  rw [T.figure_fst, mem_iUnion]
  refine ⟨h, (T.diagram.strand ρ s, T.diagram.dirVel ρ s, T.diagram.framing ρ s,
    T.diagram.colouring.ribbon ρ), ⟨⟨ρ, u, hu, 1, one_pos, 1, one_pos, 0, ?_⟩, hcube⟩, rfl⟩
  simp [dirVel, hp, hd, hf]

end CobordismGraph

variable [r.AtLeastTwo]

namespace DecoratedCobordism

variable (M : DecoratedCobordism S S')

omit [r.AtLeastTwo] in
/-- The differential of the embedding into the copy in the other part of the library. -/
theorem differential_otherChart (h : M.graph.nhd.Nonempty) {p : ℝ × ℝ × ℝ} (hp : p ∈ M.graph.nhd)
    (v : ℝ × ℝ × ℝ) :
    (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (Canon.collarModel 2) (M.graph.otherChart h) p v :
      EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1)) =
      mfderiv (𝓡∂ (2 + 1)) (Canon.collarModel 2) M.toBordismB.toOtherDiffeomorph
        (M.graph.chart h p) (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (M.graph.chart h) p v) := by
  have hc := ((M.graph.contMDiffOn_chart h).contMDiffAt
    (M.graph.isOpen_nhd.mem_nhds hp)).mdifferentiableAt (by simp)
  rw [CobordismGraph.otherChart,
    mfderiv_comp p (M.toBordismB.toOtherDiffeomorph.mdifferentiable (by simp) _) hc]
  rfl

/-- **The graph of the image follows the graph.** -/
theorem isFollowedBy_toOther :
    M.graph.IsFollowedBy M.graph.toOther M.toBordismB.toOtherDiffeomorph where
  strand e t ht := by
    obtain ⟨h, ρ, σ, hcol, -, -, hσ⟩ := M.graph.isOtherGraph_toOther.exists_ribbon e
    obtain hfree | ⟨-, hs, hcube, hN, hc, ⟨k, hk, hv⟩, w, hw, hb⟩ := hσ t ht
    · exact Or.inl hfree
    refine Or.inr ⟨_, M.graph.mem_figure_fst h ρ hs hcube,
      mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (M.graph.chart h) (M.graph.diagram.strand ρ (σ t)) w,
      k, hk, hc, hcol, ?_, ?_, ?_⟩
    · rw [hv, M.differential_otherChart h hN]
      rfl
    · rw [hb, M.differential_otherChart h hN]
    · exact ⟨M.graph.chart h, _, _, _, _, rfl, ((M.graph.contMDiffOn_chart h).contMDiffAt
        (M.graph.isOpen_nhd.mem_nhds hN)).mdifferentiableAt (by simp),
        M.graph.preservesAt_chart h _ hN, rfl, rfl, rfl, hw⟩
  strand_surj z hz := by
    rw [M.graph.figure_fst, mem_iUnion] at hz
    obtain ⟨h, z₀, ⟨⟨ρ, s, hs, a, ha, b, hb, c, rfl⟩, hcube⟩, rfl⟩ := hz
    obtain ⟨e, -, t, ht, hc⟩ := M.graph.isOtherGraph_toOther.exists_strand h ρ s hs hcube
    exact ⟨e, t, ht, hc⟩
  coupon c := by
    obtain ⟨eC, hlab, hco⟩ := M.graph.isOtherGraph_toOther.exists_coupon
    obtain ⟨g, hg, h01, hpos, hq⟩ := hco c
    have h : M.graph.nhd.Nonempty := ⟨_, M.graph.support_subset_nhd
      ⟨Or.inr (mem_iUnion.2 ⟨eC c, mem_image_of_mem _
        (show ((0 : ℝ), (0 : ℝ)) ∈ unitSquare by simp [unitSquare])⟩),
        M.graph.diagram.plaque_mem_openCube _ _ (by simp [unitSquare])⟩⟩
    have hsq : Icc (0 : ℝ × ℝ) 1 = unitSquare := Icc_prod_eq 0 1
    refine ⟨(M.graph.chart h ∘ unitSquare.domRestrict (M.graph.diagram.plaque (eC c)),
        CategoryTheory.Arrow.mk (M.graph.diagram.colouring.coupon (eC c))),
      by rw [M.graph.figure_snd]; exact mem_iUnion.2 ⟨h, eC c, rfl⟩,
      ⟨shear g, ⟨contDiff_shear hg, hsq ▸ bijOn_shear hg h01 hpos, fun q _ => rfl, ?_, ?_⟩,
        fun q hq' hq'' => hq h q (hsq ▸ hq')⟩,
      M.graph.diagram.graph.baseEnds M.graph.diagram.colouring.ribbon (eC c) false,
      M.graph.diagram.graph.baseEnds M.graph.diagram.colouring.ribbon (eC c) true,
      M.graph.diagram.graph.baseColour_eq _ _ _, M.graph.diagram.graph.baseColour_eq _ _ _,
      hlab c⟩
    · rintro ⟨u, v⟩ - (rfl | rfl)
      · exact Prod.ext (h01 v).1 rfl
      · exact Prod.ext (h01 v).2 rfl
    · intro q hq'
      rw [fderiv_shear_apply hg]
      exact hpos q (hsq ▸ hq')
  coupon_surj w hw := by
    obtain ⟨eC, -, hco⟩ := M.graph.isOtherGraph_toOther.exists_coupon
    rw [M.graph.figure_snd, mem_iUnion] at hw
    obtain ⟨h, c, rfl⟩ := hw
    obtain ⟨g, hg, h01, hpos, hq⟩ := hco (eC.symm c)
    refine ⟨eC.symm c, ?_⟩
    rw [show Icc (0 : ℝ × ℝ) 1 = unitSquare from Icc_prod_eq 0 1, image_congr (hq h),
      eC.apply_symm_apply, range_comp (M.graph.chart h), Set.range_domRestrict, image_image]
    conv_rhs => rw [← (bijOn_shear hg h01 hpos).image_eq]
    simp only [image_image]
    rfl

/-- The bands inside are joined to the drawn framings off the velocities. -/
theorem isPlainReading_toOther :
    M.IsPlainReading M.toOther M.toBordismB.toOtherDiffeomorph where
  weight := rfl
  preserves := by
    rw [show M.toBordismB.toOtherDiffeomorph.symm.trans M.toBordismB.toOtherDiffeomorph =
      Diffeomorph.refl (Canon.collarModel 2) M.toBordismB.toOther.carrier ∞ from
      Diffeomorph.ext fun x => M.toBordismB.toOtherDiffeomorph.apply_symm_apply x]
    exact Canon.isOrientationPreserving_id _
  inFace _ := M.toBordismB.toOtherDiffeomorph.apply_symm_apply _
  outFace _ := M.toBordismB.toOtherDiffeomorph.apply_symm_apply _
  image := M.image_graph_toOther
  coupons h := by
    by_contra hn
    obtain ⟨w, hw, -⟩ := M.isFollowedBy_toOther.coupon ⟨0, Nat.pos_of_ne_zero hn⟩
    rw [h] at hw
    exact hw
  band i t ht := by
    obtain ⟨j, b, k, -, rfl, -⟩ | ⟨z, hz, w, a, -, hc, -, -, hb, hat⟩ :=
      M.isFollowedBy_toOther.strand (Sum.inr i) t (Ioo_subset_Icc_self ht)
    · exact absurd (show ((b : ℕ) : ℝ) ∈ interior (Icc (0 : ℝ) 1) by rwa [interior_Icc])
        (natCast_notMem_interior M.graph.toOther i b)
    refine ⟨z, hz, w, hc, hb, fun u hu => hat.linearIndependent_segment ?_
      (M.graph.linearIndependent_of_mem_figure hz) hu⟩
    obtain ⟨φ, q, T₀, v₀, ν₀, h1, h2, h3, h4, -, h6, -⟩ := hat
    exact ⟨φ, q, T₀, ν₀, ν₀, h1, h2, h3, h4, h6, h6, inCone_self _ _⟩
  omega := M.omega_toOther

/-- **The image of a decorated cobordism reads it.** -/
theorem isReading_toOther : M.IsReading M.toOther M.toBordismB.toOtherDiffeomorph where
  __ := M.isPlainReading_toOther
  __ := M.isFollowedBy_toOther

variable {M} in
/-- **Diffeomorphic decorated cobordisms have diffeomorphic images.** -/
theorem IsDiffeomorphic.toOther {M' : DecoratedCobordism S S'} (h : M.IsDiffeomorphic M') :
    M.toOther.IsDiffeomorphic M'.toOther :=
  M.isReading_toOther.isDiffeomorphic_of_isDiffeomorphic M'.isReading_toOther h

end DecoratedCobordism

end CGP

end
