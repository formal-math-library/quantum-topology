/-
The glued cylinder as a bordism.
-/
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.CapQuotient.Collar
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.CapQuotient.Through
import Canon.Manifold.Orientation.ModelChange

/-!
# The glued cylinder as a bordism

The glued cylinder of a folded surface, charted over the half-space, is a bordism from the
surface to the folded one.  The incoming collar is that of the cylinder; away from the caps the
outgoing one is that of the cylinder as well.

## Main results

* `DefectTQFT.FRS.IsFolded.exists_bordism`: the bordism with the projection of the cylinder.
-/

open CategoryTheory MonoidalCategory DGGPR RibbonGraphB Set Filter Manifold Function
open BordismB (cylinderInCollar cylinderOutCollar)
open scoped Manifold ContDiff Topology

noncomputable section

universe v u

namespace DefectTQFT.FRS

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {S T : DecoratedSurface C} {P : ArcPairs S} {glue : S.surface.carrier → T.surface.carrier}

instance ArcPairs.compactSpace_glued : CompactSpace P.Glued :=
  ⟨P.surjective_glued.range_eq ▸ isCompact_range P.continuous_glued⟩

/-- **The glued cylinder is a bordism from the surface to the folded one.** -/
theorem IsFolded.exists_bordism (hf : IsFolded P glue) :
    ∃ (W : BordismB S.surface T.surface) (q : Icc (0 : ℝ) 1 × S.surface.carrier → W.carrier),
      Continuous q ∧ Surjective q ∧
      (∀ a b, q a = q b ↔ a = b ∨ ((a.1 : ℝ) = 1 ∧ (b.1 : ℝ) = 1 ∧ P.Identified a.2 b.2)) ∧
      (∀ p, W.inCollar p = q (cylinderInCollar _ p)) ∧
      (∀ s ∉ P.openCaps, q (⟨1, right_mem_Icc.2 zero_le_one⟩, s) = W.outEnd (glue s)) ∧
      (∀ a ∉ P.seam, ContMDiffAt ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ (2 + 1)) ∞ q a ∧
        ((Manifold.Orientation.icc 0 1).prod S.surface.orientation).PreservesAt
          W.orientation q a) ∧
      (∀ i, ∀ p ∈ CapModel.throughDomain,
        ContMDiffAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ (P.through q i) p ∧
          (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).PreservesAt
            W.orientation (P.through q i) p) ∧
      ∃ ε > (0 : ℝ), ∃ U : Set S.surface.carrier, IsOpen U ∧
        (∀ m ∈ S.marks, m.pt ∉ P.centres → m.pt ∈ U) ∧
        ∀ s ∈ U, ∀ u, halfLineCoord u < ε →
          W.outCollar (u, glue s) = q (cylinderOutCollar _ (u, s)) := by
  obtain ⟨K⟩ := hf.exists_capCharts
  let := K.chartedSpace
  have := K.isManifold
  have := K.isManifold_one
  obtain ⟨c, hc, hci, hco, hc0, hcu, ε, hε, U, hU, -, hUm, hUc⟩ := K.exists_outCollar hf
  set D := ProdOverHalfSpace.diffeomorph 2 P.Glued ∞
  have hcyl : ∀ p, cylinderInCollar S.surface.carrier p ∈ P.cylDomain := fun p h => by
    have := BordismB.cylinderInCollar_fst_lt p
    rw [h.1] at this
    norm_num at this
  have hseam : ∀ p, cylinderInCollar S.surface.carrier p ∉ P.seam := fun p h => by
    have := BordismB.cylinderInCollar_fst_lt p
    rw [show ((cylinderInCollar S.surface.carrier p).1 : ℝ) = 1 from h.1] at this
    norm_num at this
  have hin : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 2)) ((𝓡∂ 1).prod (𝓡 2)) ∞
      (P.glued ∘ cylinderInCollar S.surface.carrier) := fun p =>
    IsLocalDiffeomorphAt.comp _ _ (BordismB.isLocalDiffeomorph_cylinderInCollar (I := 𝓡 2) p)
      (K.isLocalDiffeomorphAt_glued (hcyl p))
  have hino : (BordismB.halfLine.prod S.surface.orientation).Preserves K.orientation
      (P.glued ∘ cylinderInCollar S.surface.carrier) := by
    refine Orientation.preserves_iff_forall_preservesAt.2 fun p => ?_
    obtain ⟨h1, h2⟩ := K.contMDiffAt_glued_and_preservesAt (hseam p)
    exact h2.comp (Orientation.preserves_iff_forall_preservesAt.1
      (BordismB.preserves_cylinderInCollar S.surface.orientation) p)
      (h1.mdifferentiableAt (by simp))
      ((BordismB.isLocalDiffeomorph_cylinderInCollar (I := 𝓡 2) p).contMDiffAt.mdifferentiableAt
        (by simp : (∞ : WithTop ℕ∞) ≠ 0))
  have hupper : ∀ p, P.glued (cylinderInCollar S.surface.carrier p) ∉ CapCharts.upperHalf P := by
    rintro p ⟨a, ha, e⟩
    have hlt := BordismB.cylinderInCollar_fst_lt p
    rcases P.glued_eq_iff.1 e with rfl | ⟨-, h, -⟩
    · exact absurd hlt (not_lt.2 (le_of_lt ha))
    · rw [h] at hlt
      norm_num at hlt
  let W : BordismB S.surface T.surface :=
    { carrier := ProdOverHalfSpace 2 P.Glued
      orientation := ProdOverHalfSpace.orientation 2 K.orientation
      inCollar := D ∘ P.glued ∘ cylinderInCollar S.surface.carrier
      outCollar := D ∘ c
      isLocalDiffeomorph_inCollar := fun p =>
        IsLocalDiffeomorphAt.comp _ _ (hin p) (D.isLocalDiffeomorph _)
      injective_inCollar := fun p p' h => by
        refine BordismB.injective_cylinderInCollar ?_
        rcases P.glued_eq_iff.1 (D.injective h) with h | ⟨h, -⟩
        · exact h
        · exact absurd h (ne_of_lt ((BordismB.cylinderInCollar_fst_lt p).trans (by norm_num)))
      preserves_inCollar := (ModelChange.preserves_equiv_comp_iff _ _
        fun p => (hin p).contMDiffAt.mdifferentiableAt (by simp)).2 hino
      isLocalDiffeomorph_outCollar := fun p =>
        IsLocalDiffeomorphAt.comp _ _ (hc p) (D.isLocalDiffeomorph _)
      injective_outCollar := D.injective.comp hci
      reverses_outCollar := (ModelChange.reverses_equiv_comp_iff _ _
        fun p => (hc p).contMDiffAt.mdifferentiableAt (by simp)).2 hco
      disjoint_range := disjoint_left.2 (by
        rintro _ ⟨p, rfl⟩ ⟨p', e⟩
        have e' : c p' = P.glued (cylinderInCollar S.surface.carrier p) := D.injective e
        exact hupper p (e' ▸ hcu p'))
      boundary_eq := by
        rw [ProdOverHalfSpace.boundary_eq]
        refine Subset.antisymm ?_ ?_
        · rintro _ ⟨z, hz, rfl⟩
          obtain ⟨⟨t, s⟩, rfl⟩ := P.surjective_glued z
          rcases (K.isBoundaryPoint_glued (t, s)).1 hz with h | ⟨h, ho⟩
          · refine Or.inl ⟨(halfLineMk 0, s), halfLineCoord_mk_of_nonneg le_rfl, ?_⟩
            refine congrArg D (congrArg P.glued (Prod.ext (Subtype.ext ?_) rfl))
            rw [show (t : ℝ) = 0 from h]
            exact (BordismB.cylinderInCollar_fst_eq_zero_iff _).2
              (halfLineCoord_mk_of_nonneg le_rfl)
          · refine Or.inr ⟨(halfLineMk 0, glue s), halfLineCoord_mk_of_nonneg le_rfl, ?_⟩
            refine congrArg D ?_
            rw [hc0, K.topEnd_glue hf ho]
            exact congrArg P.glued (Prod.ext (Subtype.ext h.symm) rfl)
        · rintro _ (⟨⟨u, s⟩, hu, rfl⟩ | ⟨⟨u, t⟩, hu, rfl⟩)
          · exact mem_image_of_mem _ ((K.isBoundaryPoint_glued _).2
              (Or.inl ((BordismB.cylinderInCollar_fst_eq_zero_iff _).2 hu)))
          · obtain ⟨s, hs, rfl⟩ := hf.surj t
            obtain rfl : u = halfLineMk 0 := by
              rw [← show halfLineCoord u = 0 from hu, halfLineMk_coord]
            refine mem_image_of_mem _ ?_
            show ((𝓡∂ 1).prod (𝓡 2)).IsBoundaryPoint (c (halfLineMk 0, glue s))
            rw [hc0, K.topEnd_glue hf hs]
            exact (K.isBoundaryPoint_glued _).2 (Or.inr ⟨rfl, hs⟩) }
  refine ⟨W, D ∘ P.glued, D.continuous.comp P.continuous_glued,
    D.surjective.comp P.surjective_glued, fun a b => D.injective.eq_iff.trans P.glued_eq_iff,
    fun p => rfl, fun s hs => ?_, fun a ha => ?_, fun i p hp => ?_, ε, hε, U, hU, fun m hm hmc => ?_,
    fun s hs u hu => congrArg D (hUc s hs u hu)⟩
  · show D (P.glued (CapCharts.atTop s)) = D (c (halfLineMk 0, glue s))
    rw [hc0, K.topEnd_glue hf hs]
  · obtain ⟨h1, h2⟩ := K.contMDiffAt_glued_and_preservesAt ha
    exact ⟨(D.contMDiff _).comp a h1,
      (ModelChange.preservesAt_equiv_comp_iff _ _ (h1.mdifferentiableAt (by simp))).2 h2⟩
  · obtain ⟨h1, h2⟩ := K.contMDiffAt_through_and_preservesAt i hp
    exact ⟨(D.contMDiff _).comp p h1,
      (ModelChange.preservesAt_equiv_comp_iff _ _ (h1.mdifferentiableAt (by simp))).2 h2⟩
  · obtain ⟨hnc, -⟩ := hf.marks m hm hmc
    refine hUm m.pt hnc fun i b hr => hnc ?_
    obtain ⟨hp, he⟩ := K.coord_mem i b m.pt hr
    rw [← he]
    exact P.cap_mem_closedCaps i ⟨hp.1, K.marks_avoid m hm i b hr⟩

end DefectTQFT.FRS

end
