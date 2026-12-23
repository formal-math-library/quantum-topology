/-
A straight collar of a graph coloured by a category absorbs a cylinder.
-/
import Canon.Lemmas.DGGPR.LawsHold.GraphCollar
import Canon.Lemmas.DGGPR.LawsHold.CylinderUnique
import Canon.Lemmas.CGP.CylinderPoint
import Canon.Lemmas.Manifold.CollarTwist
import Canon.Lemmas.Manifold.Orientation.CollarTwist

/-!
# A straight collar absorbs a cylinder

Where a graph consists of straight ribbons in a part of a collar, a squeeze along the collar
keeps them straight.  So such a part can be stretched, and when it is longer than `3` the graph is
the union of its squeeze and of a cylinder put into the room so made, with the vertical ribbons.

## Main results

* `DGGPR.CobordismGraph.IsStraightBelow.map`: a stretched straight part.
* `DGGPR.CobordismGraph.IsStraightBelow.absorb`: a straight part absorbs a cylinder.
-/

open scoped Manifold ContDiff Topology
open BordismB CategoryTheory MonoidalCategory RibbonGraphB Set Filter Manifold
open CGP (cylinderPoint cylinderProj)

noncomputable section

universe v u

namespace DGGPR

variable {C : Type u} {F : ClosedOrientedManifold 2}

/-- An increasing function with positive derivative maps an open interval onto an open
interval. -/
theorem image_Ioo_of_hasDerivAt {g : ℝ → ℝ} (hg : StrictMono g)
    (hd : ∀ t, ∃ d > (0 : ℝ), HasDerivAt g d t) {a b : ℝ} (hab : a ≤ b) :
    g '' Ioo a b = Ioo (g a) (g b) := by
  refine Subset.antisymm ?_ (intermediate_value_Ioo hab fun t _ => ?_)
  · rintro _ ⟨t, ht, rfl⟩
    exact ⟨hg ht.1, hg ht.2⟩
  · obtain ⟨d, -, hdt⟩ := hd t
    exact hdt.continuousAt.continuousWithinAt

/-- The image of straight ribbons along a collar under a map which moves the points along it. -/
theorem image_ribbonsOver_collarLine {X : Type} [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace (2 + 1)) X] {c : EuclideanHalfSpace 1 × F.carrier → X}
    (hc : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ (2 + 1)) ∞ c) (top : Bool)
    (P : Set (MarkedPoint C F)) {j : X → X} {g : ℝ → ℝ} (hg : StrictMono g)
    (hd : ∀ t, ∃ d > (0 : ℝ), HasDerivAt g d t) {b : ℝ} (hb : 0 ≤ b) (h0 : 0 ≤ g 0)
    (hj : ∀ u ∈ Ioo 0 b, ∀ x, MDifferentiableAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) j (c (halfLineMk u, x)))
    (hjc : ∀ u ∈ Ioo 0 b, ∀ x, j (c (halfLineMk u, x)) = c (halfLineMk (g u), x)) :
    (fun z => (⟨j z.1, mfderiv (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) j z.1 z.2.1,
      mfderiv (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) j z.1 z.2.2.1, z.2.2.2⟩ :
      Σ x : X, TangentSpace (𝓡∂ (2 + 1)) x × TangentSpace (𝓡∂ (2 + 1)) x × C)) ''
      ribbonsOver (collarLine c top) P {v | -outward top * v ∈ Ioo 0 b} =
      ribbonsOver (collarLine c top) P {v | -outward top * v ∈ Ioo (g 0) (g b)} := by
  have hpos : ∀ u ∈ Ioo 0 b, 0 < g u := fun u hu => h0.trans_lt (hg hu.1)
  rw [image_ribbonsOver (I := {v | -outward top * v ∈ Ioo 0 b})
    (f := fun v => -outward top * g (-outward top * v))
    (Ψ' := collarLine c top) (fun p _ v hv => hj _ hv p.pt)
    (fun v hv x => mdifferentiableAt_collarLine hc hv.1 x)
    (fun v hv x => mdifferentiableAt_collarLine hc
      (by rw [outward_mul_self]; exact hpos _ hv) x)
    (fun v _ => ?_) (isOpen_Ioo.preimage (by fun_prop)) fun v hv x => ?_]
  · refine congrArg (ribbonsOver _ P) (Set.ext fun v => ?_)
    constructor
    · rintro ⟨w, hw, rfl⟩
      show -outward top * (-outward top * _) ∈ Ioo (g 0) (g b)
      rw [outward_mul_self, ← image_Ioo_of_hasDerivAt hg hd hb]
      exact mem_image_of_mem g hw
    · intro hv
      have hv' : -outward top * v ∈ Ioo (g 0) (g b) := hv
      rw [← image_Ioo_of_hasDerivAt hg hd hb] at hv'
      obtain ⟨u, hu, e⟩ := hv'
      refine ⟨-outward top * u, ?_, ?_⟩
      · show -outward top * (-outward top * u) ∈ Ioo 0 b
        rwa [outward_mul_self]
      · simp only [outward_mul_self, e]
  · obtain ⟨d, hd0, hdt⟩ := hd (-outward top * v)
    refine ⟨d, hd0, ?_⟩
    have h := (hdt.comp v ((hasDerivAt_id v).const_mul (-outward top))).const_mul (-outward top)
    refine h.congr_deriv ?_
    cases top <;> simp [outward]
  · show j (c _) = c _
    rw [hjc _ hv x, outward_mul_self]

/-- A map which is the identity near a point fixes a point of a figure over it, with its
vectors. -/
theorem BordismFigure.map_point_eq_self {X : Type} [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace (2 + 1)) X] {j : X → X}
    (z : Σ x : X, TangentSpace (𝓡∂ (2 + 1)) x × TangentSpace (𝓡∂ (2 + 1)) x × C)
    (hj : j =ᶠ[𝓝 z.1] id) :
    (⟨j z.1, mfderiv (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) j z.1 z.2.1,
      mfderiv (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) j z.1 z.2.2.1, z.2.2.2⟩ :
      Σ x : X, TangentSpace (𝓡∂ (2 + 1)) x × TangentSpace (𝓡∂ (2 + 1)) x × C) = z := by
  have e := hj.mfderiv_eq (I := 𝓡∂ (2 + 1)) (I' := 𝓡∂ (2 + 1))
  rw [mfderiv_id] at e
  obtain ⟨x, v, w, c⟩ := z
  refine figurePoint_ext hj.self_of_nhds ?_ ?_ _ <;> rw [e] <;> rfl

variable [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] {S S' : DecoratedSurface C}
  {W : BordismB S.surface S'.surface} {G : CobordismGraph (S := S) (S' := S') W}
  {c : EuclideanHalfSpace 1 × F.carrier → W.carrier} {top : Bool} {P : Set (MarkedPoint C F)}
  {ε : ℝ}

namespace CobordismGraph

/-- **A stretched straight part is straight.** -/
theorem IsStraightBelow.map (hS : G.IsStraightBelow c top P ε) (hε : 0 < ε)
    (hc : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ (2 + 1)) ∞ c) (hinj : Function.Injective c)
    (ψ : W.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ W.carrier) (hψ : CGP.IsBordismEquiv W W ψ)
    {g : ℝ → ℝ} (hg : StrictMono g) (hd : ∀ t, ∃ d > (0 : ℝ), HasDerivAt g d t) (h0 : g 0 = 0)
    (hψc : ∀ u, 0 ≤ u → ∀ x, ψ (c (halfLineMk u, x)) = c (halfLineMk (g u), x)) :
    (G.map ψ hψ).IsStraightBelow c top P (g ε) := by
  have hU : c '' {q | halfLineCoord q.1 < g ε} = ψ '' (c '' {q | halfLineCoord q.1 < ε}) := by
    ext w
    constructor
    · rintro ⟨⟨a, x⟩, hq, rfl⟩
      have hq' : halfLineCoord a < g ε := hq
      obtain ⟨u, hu, e⟩ := intermediate_value_Icc (f := g) hε.le
        (fun t _ => by obtain ⟨d, -, h⟩ := hd t; exact h.continuousAt.continuousWithinAt)
        (show halfLineCoord a ∈ Icc (g 0) (g ε) by rw [h0]; exact ⟨halfLineCoord_nonneg _, hq'.le⟩)
      refine ⟨_, ⟨(halfLineMk u, x), ?_, rfl⟩, ?_⟩
      · show halfLineCoord (halfLineMk u) < ε
        rw [halfLineCoord_mk_of_nonneg hu.1]
        exact hg.lt_iff_lt.1 (e.trans_lt hq')
      · rw [hψc u hu.1, e, halfLineMk_coord]
    · rintro ⟨_, ⟨⟨a, x⟩, hq, rfl⟩, rfl⟩
      refine ⟨(halfLineMk (g (halfLineCoord a)), x), ?_, ?_⟩
      · show halfLineCoord (halfLineMk _) < g ε
        rw [halfLineCoord_mk_of_nonneg (h0.ge.trans (hg.monotone (halfLineCoord_nonneg a)))]
        exact hg hq
      · rw [← hψc _ (halfLineCoord_nonneg a), halfLineMk_coord]
  have hψi : Function.Injective ψ := ψ.injective
  refine ⟨fun q hq => ?_, ?_, fun w hw => ?_⟩
  · obtain ⟨w, hw, e⟩ := hU.subset (mem_image_of_mem c hq)
    obtain ⟨⟨a, x⟩, ha, rfl⟩ := hw
    have e' := e
    rw [← halfLineMk_coord a, hψc _ (halfLineCoord_nonneg a)] at e'
    rw [← e, G.support_map ψ hψ, hψi.mem_set_image, hS.1 _ ha]
    rw [(Prod.ext_iff.1 (hinj e')).2]
  · have hR := image_ribbonsOver_collarLine hc top P hg hd hε.le h0.ge
      (fun u _ x => ψ.mdifferentiable (by simp) _) (fun u hu x => hψc u hu.1.le x)
    rw [h0] at hR
    rw [hU, G.figure_map ψ hψ, ← hR, ← hS.2.1]
    ext z
    constructor
    · rintro ⟨⟨z₀, hz₀, rfl⟩, hz⟩
      exact ⟨z₀, ⟨hz₀, hψi.mem_set_image.1 hz⟩, rfl⟩
    · rintro ⟨z₀, ⟨hz₀, hz⟩, rfl⟩
      exact ⟨⟨z₀, hz₀, rfl⟩, mem_image_of_mem ψ hz⟩
  · rw [G.figure_map ψ hψ] at hw
    obtain ⟨w₀, hw₀, rfl⟩ := hw
    rw [hU, range_comp]
    exact (disjoint_image_iff ψ.injective).2 (hS.2.2 w₀ hw₀)

/-- **A straight part longer than `3` absorbs a cylinder.** -/
theorem IsStraightBelow.absorb (hS : G.IsStraightBelow c top P ε) (hε : 3 < ε)
    (hc : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ (2 + 1)) ∞ c) (hinj : Function.Injective c)
    {s γ : ℝ → ℝ} (hs : StrictMono s) (hsd : ∀ t, ∃ d > (0 : ℝ), HasDerivAt s d t)
    (hs0 : s 0 = 1) (hs3 : ∀ t, 3 ≤ t → s t = t)
    (hγd : ∀ t ∈ Ioo (0 : ℝ) 1, ∃ d > (0 : ℝ), HasDerivAt γ d t)
    (hγm : ∀ t ∈ Icc (0 : ℝ) 1, -outward top * γ t ∈ Icc (0 : ℝ) 1)
    (hγi : γ '' Ioo 0 1 = {v | -outward top * v ∈ Ioo (0 : ℝ) 1})
    {jC : (BordismB.cylinder F).carrier → W.carrier}
    (hjC : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, jC (cylinderPoint F t x) = collarLine c top (γ t, x))
    (hjCd : ∀ t ∈ Ioo (0 : ℝ) 1, ∀ x,
      MDifferentiableAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) jC (cylinderPoint F t x))
    (hjWd : ∀ u, 0 < u → ∀ x,
      MDifferentiableAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) (collarTwist c s) (c (halfLineMk u, x)))
    (hcover : range jC ∪ range (collarTwist c s) = univ)
    (D : Set (BordismB.cylinder F).carrier)
    (hD : ∀ z, z ∈ D ↔ cylinderProj F z ∈ MarkedPoint.pt '' P) :
    G.support = jC '' D ∪ collarTwist c s '' G.support ∧
      {z ∈ G.figure.1 | z.1 ∉ range fun x => c (halfLineMk 1, x)} =
        (BordismFigure.map jC
          (ribbonsOver (fun q => cylinderPoint F q.1 q.2) P (Ioo 0 1), ∅)).1 ∪
          (G.figure.map (collarTwist c s)).1 ∧
      G.figure.2 = (G.figure.map (collarTwist c s)).2 := by
  set jW := collarTwist c s
  set U := c '' {q | halfLineCoord q.1 < ε}
  have hs_nn : ∀ t, 0 ≤ t → 0 ≤ s t := fun t ht => zero_le_one.trans (hs0 ▸ hs.monotone ht)
  have hsε : s ε = ε := hs3 ε hε.le
  have hjWc : ∀ u, 0 ≤ u → ∀ x, jW (c (halfLineMk u, x)) = c (halfLineMk (s u), x) :=
    fun u hu x => by rw [show jW = collarTwist c s from rfl, collarTwist_apply hinj,
        halfLineMap_mk s hu]
  have hfar : ∀ w ∉ U, jW =ᶠ[𝓝 w] id := fun w hw => by
    filter_upwards [(isClosed_image_halfLineCoord_le hc.contMDiff.continuous
        3).isOpen_compl.mem_nhds
      (fun ⟨q, hq, hqw⟩ => hw ⟨q, lt_of_le_of_lt hq hε, hqw⟩)] with w' hw'
    exact collarTwist_of_notMem_image hinj hs3 hw'
  have hu1 : ∀ {u v : ℝ} {x y : F.carrier}, 0 ≤ u → 0 ≤ v →
      c (halfLineMk u, x) = c (halfLineMk v, y) → u = v := fun hu hv e => by
    have h := congrArg halfLineCoord (Prod.ext_iff.1 (hinj e)).1
    rwa [halfLineCoord_mk_of_nonneg hu, halfLineCoord_mk_of_nonneg hv] at h
  have hseamU : ∀ x, c (halfLineMk 1, x) ∈ U := fun x => ⟨(halfLineMk 1, x), by
    show halfLineCoord (halfLineMk 1) < ε
    rw [halfLineCoord_mk_of_nonneg zero_le_one]
    linarith, rfl⟩
  have hmove : ∀ w, jW w ∈ G.support ↔ w ∈ G.support := by
    intro w
    by_cases hw : w ∈ U
    · obtain ⟨⟨a, x⟩, ha, rfl⟩ := hw
      have ha' : halfLineCoord a < ε := ha
      rw [hS.1 _ ha, ← halfLineMk_coord a, hjWc _ (halfLineCoord_nonneg a), hS.1 _ ?_]
      show halfLineCoord (halfLineMk _) < ε
      rw [halfLineCoord_mk_of_nonneg (hs_nn _ (halfLineCoord_nonneg a)), ← hsε]
      exact hs ha'
    · rw [(hfar w hw).self_of_nhds]
      rfl
  have hjCD : ∀ z, jC z ∈ G.support ↔ z ∈ D := by
    intro z
    obtain ⟨t, ht, hz⟩ := CGP.exists_eq_cylinderPoint F z
    rw [hD, hz, hjC t ht, CGP.cylinderProj_cylinderPoint]
    refine hS.1 (halfLineMk (-outward top * γ t), cylinderProj F z) ?_
    show halfLineCoord (halfLineMk _) < ε
    rw [halfLineCoord_mk_of_nonneg (hγm t ht).1]
    linarith [(hγm t ht).2]
  -- the images of the ribbons
  have hCimg : (BordismFigure.map jC
      (ribbonsOver (fun q => cylinderPoint F q.1 q.2) P (Ioo 0 1), (∅ : Set ((unitSquare →
        (BordismB.cylinder F).carrier) × Arrow C)))).1 =
      ribbonsOver (collarLine c top) P {v | -outward top * v ∈ Ioo (0 : ℝ) 1} := by
    rw [← hγi]
    refine image_ribbonsOver (fun p _ t ht => hjCd t ht p.pt) (fun t ht x => ?_) (fun t ht x => ?_)
      hγd isOpen_Ioo fun t ht x => hjC t (Ioo_subset_Icc_self ht) x
    · exact ((CGP.contMDiffOn_cylinderPoint F).contMDiffAt
        ((isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨ht, mem_univ _⟩)).mdifferentiableAt (by simp)
    · exact mdifferentiableAt_collarLine hc (hγi.subset (mem_image_of_mem γ ht)).1 x
  have hWimg := image_ribbonsOver_collarLine (j := jW) hc top P hs hsd (by linarith : (0 : ℝ) ≤ ε)
    (hs0 ▸ zero_le_one) (fun u hu x => hjWd u hu.1 x) (fun u hu x => hjWc u hu.1.le x)
  rw [hs0, hsε, ← hS.2.1] at hWimg
  refine ⟨?_, ?_, ?_⟩
  · ext z
    constructor
    · intro hz
      rcases (hcover ▸ mem_univ z : z ∈ range jC ∪ range jW) with ⟨w, rfl⟩ | ⟨w, rfl⟩
      · exact Or.inl ⟨w, (hjCD w).1 hz, rfl⟩
      · exact Or.inr ⟨w, (hmove w).1 hz, rfl⟩
    · rintro (⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩)
      · exact (hjCD w).2 hw
      · exact (hmove w).2 hw
  · rw [hCimg]
    have hsub : ∀ {I : Set ℝ}, I ⊆ {v | -outward top * v ∈ Ioo 0 ε} →
        ribbonsOver (collarLine c top) P I ⊆ {z ∈ G.figure.1 | z.1 ∈ U} := by
      intro I hI z hz
      rw [hS.2.1]
      obtain ⟨p, hp, v, hv, hz⟩ := mem_ribbonsOver_iff.1 hz
      exact mem_ribbonsOver_iff.2 ⟨p, hp, v, hI hv, hz⟩
    have hoff : ∀ {z : Σ x : W.carrier,
        TangentSpace (𝓡∂ (2 + 1)) x × TangentSpace (𝓡∂ (2 + 1)) x × C} {v : ℝ}
        {p : MarkedPoint C F}, z ∈ coreFigure (collarLine c top) p v → 0 ≤ -outward top * v →
        -outward top * v ≠ 1 → z.1 ∉ range fun x => c (halfLineMk 1, x) := by
      intro z v p hz hv hne
      rw [fst_of_mem_coreFigure hz]
      rintro ⟨y, hy⟩
      exact hne (hu1 zero_le_one hv hy).symm
    ext z
    constructor
    · rintro ⟨hz, hzs⟩
      by_cases hzU : z.1 ∈ U
      · obtain ⟨p, hp, v, hv, hzv⟩ := mem_ribbonsOver_iff.1 (hS.2.1.subset ⟨hz, hzU⟩)
        rcases lt_trichotomy (-outward top * v) 1 with h | h | h
        · exact Or.inl (mem_ribbonsOver_iff.2 ⟨p, hp, v, ⟨hv.1, h⟩, hzv⟩)
        · refine absurd ⟨p.pt, ?_⟩ hzs
          rw [fst_of_mem_coreFigure hzv, collarLine, h]
        · obtain ⟨z₀, ⟨hz₀, -⟩, rfl⟩ := hWimg.ge (mem_ribbonsOver_iff.2 ⟨p, hp, v, ⟨h, hv.2⟩, hzv⟩)
          exact Or.inr ⟨z₀, hz₀, rfl⟩
      · exact Or.inr ⟨z, hz, BordismFigure.map_point_eq_self z (hfar z.1 hzU)⟩
    · rintro (hz | ⟨z₀, hz₀, rfl⟩)
      · obtain ⟨p, hp, v, hv, hzv⟩ := mem_ribbonsOver_iff.1 hz
        exact ⟨(hsub (fun w hw => ⟨hw.1, hw.2.trans (by linarith)⟩) hz).1,
          hoff hzv hv.1.le hv.2.ne⟩
      · by_cases hzU : z₀.1 ∈ U
        · have hm := hWimg.subset ⟨z₀, ⟨hz₀, hzU⟩, rfl⟩
          obtain ⟨p, hp, v, hv, hzv⟩ := mem_ribbonsOver_iff.1 hm
          exact ⟨(hsub (fun w hw => ⟨one_pos.trans hw.1, hw.2⟩) hm).1,
            hoff hzv (zero_le_one.trans hv.1.le) hv.1.ne'⟩
        · simp only [BordismFigure.map_point_eq_self z₀ (hfar z₀.1 hzU)]
          exact ⟨hz₀, fun ⟨x, hx⟩ => hzU (hx ▸ hseamU x)⟩
  · refine Eq.symm ((image_congr (g := id) fun w hw => ?_).trans (image_id _))
    exact Prod.ext (funext fun q => (hfar _
      (Set.disjoint_left.1 (hS.2.2 w hw) (mem_range_self q))).self_of_nhds) rfl

end CobordismGraph

end DGGPR

end
