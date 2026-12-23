/-
The graph dual to the collar of a region, between the halved dual marks and the top of a lens.
-/
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.RegionLens.RegionCollar
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.RegionValue.LensSurface
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Invariance.FreeEnds

/-!
# The graph of a collar

With the colours of a special orbifold datum the free legs of the collar of a region end below
at the marks dual to its triangulation, with halved vectors, and above at the marks of the top of
a lens, with half the vectors of the double.  So its dual graph is a graph in the cylinder
between these two surfaces.

## Main results

* `FieldTheoryResults.Orbifold.RegionCollar.hasSmoothEnds`: the ends are smooth and the marks match.
* `FieldTheoryResults.Orbifold.RegionCollar.exists_graph`: the graph.
-/

open Set Filter Function Topology CategoryTheory MonoidalCategory
open DGGPR DefectTQFT
open DefectTQFT.TetraSystem (inward faceWeights legPoint_one legFrame_one legFrame_eq_of_germ)
open scoped Manifold ContDiff
open Canon.StandardSurface (lift)

noncomputable section

universe w v u

namespace FieldTheoryResults.Orbifold

variable {g : ℕ} {δ : RegionIndex g → C(stdSimplex ℝ (Fin 3), ℝ × ℝ)} {h₀ : 1 + g ≤ g + 2}
  {K : ℝ × ℝ × ℝ → ℂ} {hδ : IsRegionPattern g δ} {hK : IsRegionChart h₀ δ K}

/-- The germ at the centre of a triangle of the double is that of the region on its sheet. -/
theorem centreGerm_doublePattern (x : RegionIndex g) (c : Bool) :
    (doublePattern hδ hK).centreGerm (doubleIndex g (x, c)) =
      lift g c ∘ centreMap (δ x) := by
  funext z
  show (doublePattern hδ hK).centreGerm (doubleIndex g (x, c)) z = _
  unfold SurfacePattern.centreGerm
  split_ifs with h
  · rw [doublePattern_tri]
    exact (congrArg (lift g c) (dif_pos h : centreMap (δ x) z = _)).symm
  · rw [doublePattern_tri]
    exact (congrArg (lift g c) (dif_neg h : centreMap (δ x) z = _)).symm

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] {k : Type w} [Field k] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C} (D : SpecialOrbifoldDatum k θ)

namespace RegionCollar

variable (A : RegionCollar hδ hK)

omit [BraidedCategory C] [RightRigidCategory C] [Category.{v} C] [MonoidalCategory C] in
/-- The leg over a triangle of the double ends at its mark with half its vector. -/
theorem legFrame_top (T : C) (x : RegionIndex g) (c : Bool) :
    A.system.legFrame (A.top (doubleIndex g (x, c))) 1 =
      CGP.collarFlow (BordismB.cylinder (atomSurface g).surface).outCollar
        (lensMark hδ hK (inv_pos.2 (two_pos (α := ℝ))) T (c, x)).pt
        (lensMark hδ hK (inv_pos.2 (two_pos (α := ℝ))) T (c, x)).vec 0 := by
  set W := BordismB.cylinder (atomSurface g).surface
  have hface : (fun z : ℝ × ℝ => A.system.chart (A.top (doubleIndex g (x, c))).1
      (inward (A.top (doubleIndex g (x, c))).2 z.1 z.2 0)) =ᶠ[𝓝 0]
      (fun y => W.outCollar (Manifold.halfLineMk 0, y)) ∘ (lift g c ∘ centreMap (δ x)) := by
    filter_upwards [A.isTop.eventually_chart_eq_outEnd (doubleIndex g (x, c))] with z hz
    exact hz.trans (congrArg _ (congrFun (centreGerm_doublePattern x c) z))
  have hg : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (lift g c ∘ centreMap (δ x)) 0 := by
    rw [← centreGerm_doublePattern (hδ := hδ) (hK := hK)]
    exact ((isSmooth_doublePattern hδ hK).isLocalDiffeomorphAt _).mdifferentiableAt (by simp)
  have hc := W.isLocalDiffeomorph_outCollar
  refine (legFrame_one hface).trans ((tangentMap_collar hc hg 0 _).trans
    (congrArg (fun w : EuclideanSpace ℝ (Fin 2) => CGP.collarFlow W.outCollar
      ((lift g c ∘ centreMap (δ x)) 0) w 0) ((congrArg _ ?_).trans
        ((mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (lift g c ∘ centreMap (δ x)) 0).map_smul (2⁻¹ : ℝ)
          ((1 : ℝ), (0 : ℝ))))))
  show _ = ((2⁻¹ : ℝ) * 1, (2⁻¹ : ℝ) * 0)
  norm_num

/-- The free faces at height zero are shared with every triangulated cylinder over the
triangulation. -/
theorem exists_shared_bottom
    (t : BordismTriangulation (BordismB.cylinder (atomSurface g).surface) A.triangulation
      A.triangulation) (f : Fin (doublePattern hδ hK).card × Fin 6) :
    ∃ b, (orbifoldSystem t).mate b = none ∧
      (orbifoldSystem t).outgoing b = A.system.outgoing (A.bottom f) ∧
      (fun z : ℝ × ℝ => (orbifoldSystem t).chart b.1 (inward b.2 z.1 z.2 0)) =ᶠ[𝓝 0]
        fun z => A.system.chart (A.bottom f).1 (inward (A.bottom f).2 z.1 z.2 0) := by
  obtain ⟨r, hr⟩ := A.range_faceMapping_bottom.subset ⟨f, rfl⟩
  obtain ⟨b, hb, e⟩ : faceMapping A.system (A.bottom f) ∈ freeFaces (orbifoldSystem t) := by
    rw [freeFaces_orbifoldSystem]
    exact Or.inl ⟨r, hr⟩
  refine ⟨b, hb, outgoing_eq_of_faceMapping_eq (isOriented_orbifoldSystem t) A.isOriented hb
    (A.isBottom.mate_eq_none f) e, ?_⟩
  filter_upwards [eventually_small] with z hz
  rw [(orbifoldSystem t).chart_inward_face b hz.1 hz.2,
    A.system.chart_inward_face (A.bottom f) hz.1 hz.2]
  exact congrFun e _

/-- The leg under a flag ends in the incoming end. -/
theorem legPoint_bottom_ne (f : Fin (doublePattern hδ hK).card × Fin 6)
    (y : (atomSurface g).surface.carrier) :
    A.system.legPoint (A.bottom f) 1 ≠
      (BordismB.cylinder (atomSurface g).surface).outEnd y := by
  obtain ⟨r, hr⟩ := A.range_faceMapping_bottom.subset ⟨f, rfl⟩
  rw [legPoint_one, A.system.chart_inward_face (A.bottom f) (by norm_num) (by norm_num)]
  intro e
  exact (BordismB.cylinder (atomSurface g).surface).inCollar_ne_outCollar _ _
    ((congrFun hr _).trans e)

/-- The marks dual to the triangulation are at the legs under the flags. -/
theorem exists_bottom_mark (f : Fin (doublePattern hδ hK).card × Fin 6) :
    ∃ p ∈ Set.range (halfDualMark D A.triangulation),
      p.colour = D.T ∧ p.positive = !A.system.outgoing (A.bottom f) ∧
        A.system.legFrame (A.bottom f) 1 = CGP.collarFlow
          (BordismB.cylinder (atomSurface g).surface).inCollar p.pt p.vec 0 := by
  obtain ⟨t, -⟩ := exists_bordismTriangulation (BordismB.cylinder (atomSurface g).surface)
    A.triangulation A.triangulation
  obtain ⟨b, hb, ho, e⟩ := A.exists_shared_bottom t f
  have hleg' : A.system.legFrame (A.bottom f) 1 = (orbifoldSystem t).legFrame b 1 :=
    (legFrame_eq_of_germ (S := halfDualSurface D (atomSurface g) A.triangulation)
      (S' := halfDualSurface D (atomSurface g) A.triangulation)
      (V := BordismB.cylinder (atomSurface g).surface) e).symm
  rw [hleg', ← ho]
  rcases (hasSmoothEnds_datumData (S := atomSurface g) (S' := atomSurface g) D t
    fun _ _ _ => 0).marksMatch.free b hb with ⟨p, hp, hcol, hpos, hleg⟩ | ⟨p, -, -, -, hleg⟩
  · exact ⟨p, hp, hcol, hpos, hleg⟩
  · refine absurd ?_ (A.legPoint_bottom_ne f p.pt)
    exact congrArg Bundle.TotalSpace.proj (hleg'.trans hleg)

/-- **The ends of the collar are smooth and the marks match**: below the dual marks with halved
vectors, above the marks of the top of a lens with half the vectors of the double. -/
theorem hasSmoothEnds (w : Fin A.system.card → Fin 4 → Fin 4 → ℕ) :
    HasSmoothEnds (S := halfDualSurface D (atomSurface g) A.triangulation)
      (S' := lensSurface hδ hK (inv_pos.2 (two_pos (α := ℝ))) D.T)
      (V := BordismB.cylinder (atomSurface g).surface)
      (datumData D A.system w) := by
  obtain ⟨t, -⟩ := exists_bordismTriangulation (BordismB.cylinder (atomSurface g).surface)
    A.triangulation A.triangulation
  have H := hasSmoothEnds_datumData (S := atomSurface g) (S' := atomSurface g) D t fun _ _ _ => 0
  have legs : ∀ f b, (fun z : ℝ × ℝ => (orbifoldSystem t).chart b.1 (inward b.2 z.1 z.2 0))
      =ᶠ[𝓝 0] (fun z => A.system.chart (A.bottom f).1 (inward (A.bottom f).2 z.1 z.2 0)) →
      A.system.legPoint (A.bottom f) 1 = (orbifoldSystem t).legPoint b 1 := fun f b e => by
    rw [legPoint_one, legPoint_one]
    exact e.eq_of_nhds.symm
  refine ⟨fun a ha => ?_, fun a ha => ?_, fun p hp => ?_, fun p hp => ?_⟩
  · rcases (A.mate_eq_none_iff a).1 ha with ⟨i, rfl⟩ | ⟨f, rfl⟩
    · have hloc := (isSmooth_doublePattern hδ hK).isLocalDiffeomorphAt i
      exact Or.inr ⟨_, hloc.contMDiffAt.of_le (by simp),
        (hloc.mfderivToContinuousLinearEquiv (by simp)).bijective,
        A.isTop.eventually_chart_eq_outEnd i⟩
    · obtain ⟨b, hb, -, e⟩ := A.exists_shared_bottom t f
      rcases H.free_smooth b hb with ⟨q, h₁, h₂, h₃⟩ | ⟨q, h₁, h₂, h₃⟩
      · exact Or.inl ⟨q, h₁, h₂, e.symm.trans h₃⟩
      · refine absurd ?_ (A.legPoint_bottom_ne f (q 0))
        rw [legPoint_one]
        exact (e.symm.trans h₃).self_of_nhds
  · rcases (A.mate_eq_none_iff a).1 ha with ⟨i, rfl⟩ | ⟨f, rfl⟩
    · obtain ⟨⟨x, c⟩, rfl⟩ := (doubleIndex g).surjective i
      refine Or.inr ⟨lensMark hδ hK _ D.T (c, x), ⟨(c, x), rfl⟩, rfl, ?_,
        A.legFrame_top D.T x c⟩
      refine Eq.trans ?_ (A.isTop.outgoing_eq _).symm
      rw [doublePattern_positive]
      show ((!regionClockwise x) == c) = _
      cases regionClockwise x <;> cases c <;> rfl
    · exact Or.inl (A.exists_bottom_mark D f)
  · obtain ⟨b, hb, hpt⟩ := H.marksMatch.bottom p hp
    obtain ⟨s, hs⟩ | ⟨s, hs⟩ := (freeFaces_orbifoldSystem t).subset ⟨b, hb, rfl⟩
    · obtain ⟨f, hf⟩ := A.range_faceMapping_bottom.symm.subset ⟨s, rfl⟩
      refine ⟨A.bottom f, A.isBottom.mate_eq_none f, Eq.trans ?_ hpt⟩
      refine legs f b ?_
      filter_upwards [eventually_small] with z hz
      rw [(orbifoldSystem t).chart_inward_face b hz.1 hz.2,
        A.system.chart_inward_face (A.bottom f) hz.1 hz.2]
      exact congrFun (hs.symm.trans hf.symm) _
    · rw [legPoint_one,
        (orbifoldSystem t).chart_inward_face b (by norm_num) (by norm_num)] at hpt
      exact absurd (hpt.symm.trans (congrFun hs _).symm)
        ((BordismB.cylinder (atomSurface g).surface).inCollar_ne_outCollar _ _)
  · obtain ⟨⟨c, x⟩, rfl⟩ := hp
    exact ⟨A.top (doubleIndex g (x, c)), A.isTop.mate_eq_none _,
      congrArg Bundle.TotalSpace.proj (A.legFrame_top D.T x c)⟩

/-- **The graph of the collar**: the figure of the coloured system in the cylinder. -/
theorem exists_graph (w : Fin A.system.card → Fin 4 → Fin 4 → ℕ) :
    ∃ G : CobordismGraph (S := halfDualSurface D (atomSurface g) A.triangulation)
        (S' := lensSurface hδ hK (inv_pos.2 (two_pos (α := ℝ))) D.T)
        (BordismB.cylinder (atomSurface g).surface),
      G.figure = (datumData D A.system w).innerFigure := by
  have hd := (A.hasSmoothEnds D w).marksMatch
  obtain ⟨G, hG, -⟩ := (TetraSystem.DualData.ribbons
    (S := halfDualSurface D (atomSurface g) A.triangulation)
    (S' := lensSurface hδ hK (inv_pos.2 (two_pos (α := ℝ))) D.T)
    (W := BordismB.cylinder (atomSurface g).surface)
    (datumData D A.system w) A.isRegular hd).exists_cobordismGraph
  exact ⟨G, hG.trans (TetraSystem.DualData.figure_ribbons
    (S := halfDualSurface D (atomSurface g) A.triangulation)
    (S' := lensSurface hδ hK (inv_pos.2 (two_pos (α := ℝ))) D.T)
    (W := BordismB.cylinder (atomSurface g).surface)
    (datumData D A.system w) A.isRegular hd)⟩

end RegionCollar

end FieldTheoryResults.Orbifold

end
