/-
Decorated cobordisms in the other part of the library.
-/
import Canon.Bridge.Proofs.CGP.State.Cobordism.Class
import Canon.Bridge.Proofs.CGP.State.Cobordism.Graph

/-!
# Decorated cobordisms in the other part of the library

A decorated cobordism of this library becomes one of the other part of the library: the same bordism and
weight, an embedded graph that reads its graph, and minus the class on the complement.

## Main definitions

* `CGP.DecoratedCobordism.toOther`: the decorated cobordism of the other part of the library.

## Main results

* `CGP.DecoratedCobordism.image_graph_toOther`: the points of its graph.
* `CGP.DecoratedCobordism.omega_toOther`: its class.
-/

open scoped Manifold ContDiff
open AlgebraicTopology BordismB QuantumGroup.UnrolledSl2 RibbonGraphB RibbonGraphB.Diagram Set

noncomputable section

namespace CGP.DecoratedCobordism

variable {r : ℕ} [NeZero r] [r.AtLeastTwo] {S T : DecoratedSurface r}
  (M : DecoratedCobordism S T)

omit [r.AtLeastTwo] in
/-- A point of the embedding lies inside the copy in the other part of the library. -/
theorem toOther_chart_mem_interior (h : M.graph.nhd.Nonempty) {q : ℝ × ℝ × ℝ}
    (hq : q ∈ M.graph.nhd) :
    M.toBordismB.toOtherDiffeomorph (M.graph.chart h q) ∈
      (Canon.collarModel 2).interior M.toBordismB.toOther.carrier :=
  ((M.toBordismB.toOtherDiffeomorph.isLocalDiffeomorph _).isInteriorPoint_iff (by simp)).1
    (M.graph.isInteriorPoint_chart h hq)

omit [NeZero r] in
/-- The ends of an edge are no inner parameters. -/
theorem natCast_notMem_interior {X : Type} [TopologicalSpace X]
    [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin 2)) (EuclideanHalfSpace 1)) X]
    [IsManifold (Canon.collarModel 2) ∞ X]
    (G : Canon.EmbeddedRibbonGraph (Canon.UnrolledWeightModule r)
      (Canon.CouponColour (Canon.UnrolledWeightModule r)) (Canon.collarModel 2) X)
    (i : Fin G.numEdges) (b : Fin 2) : ((b : ℕ) : ℝ) ∉ interior (G.domain (Sum.inr i)) := by
  show ((b : ℕ) : ℝ) ∉ interior (Icc (0 : ℝ) 1)
  rw [interior_Icc]
  obtain rfl | rfl : b = 0 ∨ b = 1 := by omega
  all_goals simp

/-- The inner points of the embedded graph are inside. -/
theorem toOther_curve_mem_interior (e : M.graph.toOther.Strand) {t : ℝ}
    (ht : t ∈ interior (M.graph.toOther.domain e)) :
    M.graph.toOther.curve e t ∈ (Canon.collarModel 2).interior M.toBordismB.toOther.carrier := by
  obtain ⟨h, ρ, σ, -, -, -, hσ⟩ := M.graph.isOtherGraph_toOther.exists_ribbon e
  obtain ⟨i, b, k, rfl, rfl, -⟩ | ⟨-, -, -, hmem, hc, -⟩ := hσ t (interior_subset ht)
  · exact absurd ht (natCast_notMem_interior _ i b)
  rw [hc]
  exact M.toOther_chart_mem_interior h hmem

/-- Every strand of the embedded graph passes an inner point of a ribbon. -/
theorem exists_inner_point (e : M.graph.toOther.Strand) :
    ∃ (h : M.graph.nhd.Nonempty) (ρ : Fin M.graph.diagram.graph.ribbons) (s t : ℝ),
      s ∈ Ioo (0 : ℝ) 1 ∧ t ∈ interior (M.graph.toOther.domain e) ∧
      M.graph.toOther.curve e t = M.toBordismB.toOtherDiffeomorph
        (M.graph.chart h (M.graph.diagram.strand ρ s)) ∧
      (∃ a : ℝ, 0 < a ∧ M.graph.toOther.velocity e t =
        a • mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (Canon.collarModel 2)
          (M.toBordismB.toOtherDiffeomorph ∘ M.graph.chart h) (M.graph.diagram.strand ρ s)
          (outward (M.graph.diagram.graph.dir ρ) • deriv (M.graph.diagram.strand ρ) s)) ∧
      M.graph.toOther.strandColour e =
        Bridge.toOtherObj (M.graph.diagram.colouring.ribbon ρ) := by
  obtain ⟨h, ρ, σ, hcol, hσc, hmono, hσ⟩ := M.graph.isOtherGraph_toOther.exists_ribbon e
  obtain ⟨t, ht, hfr⟩ : ∃ t ∈ interior (M.graph.toOther.domain e), Int.fract (σ t) ≠ 0 := by
    obtain ⟨a, b, hab, hsub⟩ : ∃ a b : ℝ, a < b ∧
        Icc a b ⊆ interior (M.graph.toOther.domain e) := by
      refine ⟨1 / 3, 2 / 3, by norm_num, ?_⟩
      rcases e with i | i
      · simp [Canon.EmbeddedRibbonGraph.domain]
      · simp only [Canon.EmbeddedRibbonGraph.domain, Sum.elim_inr, interior_Icc]
        exact fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩
    by_contra hall
    push Not at hall
    have hne : σ a ≠ σ b := fun heq => (hmono hab).ne (by simp only [heq])
    obtain ⟨z, hz, hzi⟩ : ∃ z ∈ uIoo (σ a) (σ b), Int.fract z ≠ 0 := by
      have hlt := min_lt_max.2 hne
      rcases eq_or_ne (Int.fract ((min (σ a) (σ b) + max (σ a) (σ b)) / 2)) 0 with h0 | h0
      · set m := (min (σ a) (σ b) + max (σ a) (σ b)) / 2 with hm
        set δ := min ((max (σ a) (σ b) - min (σ a) (σ b)) / 4) (1 / 2)
        have hδ : 0 < δ := lt_min (by linarith) (by norm_num)
        have hδ1 := min_le_left ((max (σ a) (σ b) - min (σ a) (σ b)) / 4) (1 / 2 : ℝ)
        have hδ2 := min_le_right ((max (σ a) (σ b) - min (σ a) (σ b)) / 4) (1 / 2 : ℝ)
        refine ⟨m + δ, ⟨by linarith, by linarith⟩, ?_⟩
        obtain ⟨k, hk⟩ : ∃ k : ℤ, (k : ℝ) = m := ⟨⌊m⌋, (Int.fract_eq_zero_iff.1 h0).choose_spec ▸
          by simp⟩
        rw [← hk, Int.fract_intCast_add, Int.fract_eq_self.2 ⟨hδ.le, by linarith⟩]
        exact hδ.ne'
      · exact ⟨_, ⟨by linarith, by linarith⟩, h0⟩
    obtain ⟨t, ht, htz⟩ := intermediate_value_uIcc (hσc.continuousOn (s := uIcc a b))
      (Ioo_subset_Icc_self hz)
    rw [uIcc_of_le hab.le] at ht
    exact hzi (htz ▸ hall t (hsub ht))
  obtain ⟨i, b, -, rfl, rfl, -⟩ | ⟨hs, -, -, -, hc, ⟨k, hk, hv⟩, -⟩ := hσ t (interior_subset ht)
  · exact absurd ht (natCast_notMem_interior _ i b)
  replace hs := hs ht
  have hfr' : Int.fract (σ t) ∈ Ioo (0 : ℝ) 1 :=
    ⟨lt_of_le_of_ne (Int.fract_nonneg _) (Ne.symm hfr), Int.fract_lt_one _⟩
  have key : M.graph.diagram.strand ρ (Int.fract (σ t)) = M.graph.diagram.strand ρ (σ t) ∧
      deriv (M.graph.diagram.strand ρ) (Int.fract (σ t)) =
        deriv (M.graph.diagram.strand ρ) (σ t) := by
    rcases hs with ha | hI
    · refine ⟨M.graph.diagram.strand_fract ha _, ?_⟩
      have hd := (M.graph.diagram.annulus_deriv_periodic ha).sub_int_mul_eq ⌊σ t⌋ (x := σ t)
      rw [mul_one] at hd
      exact hd
    · rw [Int.fract_eq_self.2 ⟨hI.1.le, hI.2⟩]
      exact ⟨rfl, rfl⟩
  refine ⟨h, ρ, Int.fract (σ t), t, hfr', ht, ?_, ⟨k, hk, ?_⟩, hcol⟩
  · rw [key.1]
    exact hc
  · rw [key.1, key.2]
    exact hv

/-- Every inner point of a ribbon lies on a strand of its colour. -/
theorem exists_strand_through (h : M.graph.nhd.Nonempty)
    (ρ : Fin M.graph.diagram.graph.ribbons) {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    ∃ e : M.graph.toOther.Strand, ∃ t ∈ M.graph.toOther.domain e,
      M.graph.toOther.curve e t = M.toBordismB.toOtherDiffeomorph
        (M.graph.chart h (M.graph.diagram.strand ρ s)) ∧
      M.graph.toOther.strandColour e =
        Bridge.toOtherObj (M.graph.diagram.colouring.ribbon ρ) := by
  obtain ⟨e, hcol, t, ht, hc⟩ := M.graph.isOtherGraph_toOther.exists_strand h ρ s
    (Ioo_subset_Icc_self hs)
    (M.graph.diagram.strand_mem_openCube ρ s (Ioo_subset_Icc_self hs) fun e _ he => by
      cases e <;> simp [level] at he <;> linarith [hs.1, hs.2])
  exact ⟨e, t, ht, hc, hcol⟩

/-- **A decorated cobordism in the other part of the library.** -/
@[reducible]
def toOther : Canon.DecoratedCobordism S.toOther T.toOther where
  bordism := M.toBordismB.toOther
  weight := M.weight
  graph := M.graph.toOther
  endEquiv := M.graph.isOtherGraph_toOther.exists_endEquiv.choose
  isMarkedEnd := M.graph.isOtherGraph_toOther.exists_endEquiv.choose_spec
  image_inter_boundary := M.graph.isOtherGraph_toOther.inter_boundary
  omega := M.classOther M.graph.image_toOther
  omega_inFace := M.map_inFace_classOther M.graph.image_toOther
  omega_outFace := M.map_outFace_classOther M.graph.image_toOther
  omega_meridian := M.weightDegree_classOther_meridian M.graph.image_toOther
    (fun e _ ht => M.toOther_curve_mem_interior e ht) M.exists_inner_point
  admissible := M.admissible_classOther M.graph.image_toOther
    fun h ρ _ hs => M.exists_strand_through h ρ hs

/-- The points of the image are the image of the points. -/
theorem image_graph_toOther :
    M.toOther.graph.image = M.toBordismB.toOtherDiffeomorph '' M.graph.support :=
  M.graph.image_toOther

/-- The class of the image is minus the class, read along any map of the complements over the
identity. -/
theorem omega_toOther (j : C(M.toOther.Complement, ↥(M.graph.support)ᶜ))
    (h : MapsTo j (Subtype.val ⁻¹' M.toOther.basePoints) M.graph.basePoints)
    (hj : ∀ p, M.toBordismB.toOtherDiffeomorph (j p).1 = p.1) :
    M.toOther.omega = -Canon.RelativeCohomologyOne.map j h
      (relativeCohomology.equivOther (A := ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) _
        M.cohomologyClass) := by
  refine congrArg Neg.neg (Canon.RelativeCohomologyOne.map_congr
    (ContinuousMap.ext fun p => Subtype.ext ?_) _ _ _)
  exact M.toBordismB.toOtherDiffeomorph.injective
    ((M.toBordismB.toOtherDiffeomorph.apply_symm_apply _).trans (hj p).symm)

end CGP.DecoratedCobordism

end
