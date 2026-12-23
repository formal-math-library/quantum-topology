/-
Collar self-maps which keep the lines over the marked points keep straight ribbons.
-/
import Canon.Lemmas.Bordism.CollarUnique
import Canon.Lemmas.DGGPR.LawsHold.CollarAbsorption
import Canon.Lemmas.DefectTQFT.Collar.LineDerivative

/-!
# Collar self-maps and straight ribbons

A diffeomorphism of `[0, ∞) × F` which is the identity far out, fixes the end, keeps the half
lines over the marked points and multiplies their framings, modulo the lines, by positive
numbers, induces through a collar a diffeomorphism which fixes every figure that is straight in
a part of the collar containing the support.

## Main results

* `DefectTQFT.image_coreFigure_of_mfderiv`: the image of straight framed points from the values
  of a differential.
* `DefectTQFT.figure_map_collarMapDiffeomorph`: a straightened graph is fixed.
-/

open Set Filter Topology Function Manifold
open scoped Manifold ContDiff
open BordismB DGGPR CategoryTheory MonoidalCategory RibbonGraphB

noncomputable section

universe v u

namespace DefectTQFT

variable {C : Type u} {F : ClosedOrientedManifold 2}

/-- The image of the straight framed points at one parameter, given the values of the
differential on the vectors along and across the line. -/
theorem image_coreFigure_of_mfderiv {X Y : Type} [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace (2 + 1)) X] [TopologicalSpace Y]
    [ChartedSpace (EuclideanHalfSpace (2 + 1)) Y] {Ψ : ℝ × F.carrier → X}
    {Ψ' : ℝ × F.carrier → Y} {j : X → Y} {p : MarkedPoint C F} {v v' d b k : ℝ}
    (hd : 0 < d) (hb : 0 < b) {D S D' S' : EuclideanSpace ℝ (Fin (2 + 1))}
    (hD : D = mfderiv 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) (fun t => Ψ (t, p.pt)) v 1)
    (hS : S = mfderiv (𝓡 2) (𝓡∂ (2 + 1)) (fun y => Ψ (v, y)) p.pt p.vec)
    (hD' : D' = mfderiv 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) (fun t => Ψ' (t, p.pt)) v' 1)
    (hS' : S' = mfderiv (𝓡 2) (𝓡∂ (2 + 1)) (fun y => Ψ' (v', y)) p.pt p.vec)
    (hpt : j (Ψ (v, p.pt)) = Ψ' (v', p.pt))
    (htan : (mfderiv (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) j (Ψ (v, p.pt)) D :
      EuclideanSpace ℝ (Fin (2 + 1))) = d • D')
    (hnor : (mfderiv (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) j (Ψ (v, p.pt)) S :
      EuclideanSpace ℝ (Fin (2 + 1))) = b • S' + k • D') :
    (fun z => (⟨j z.1, mfderiv (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) j z.1 z.2.1,
      mfderiv (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) j z.1 z.2.2.1, z.2.2.2⟩ :
      Σ x : Y, TangentSpace (𝓡∂ (2 + 1)) x × TangentSpace (𝓡∂ (2 + 1)) x × C)) ''
      coreFigure Ψ p v = coreFigure Ψ' p v' := by
  set L : EuclideanSpace ℝ (Fin (2 + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (2 + 1)) :=
    mfderiv (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) j (Ψ (v, p.pt))
  subst hD hS hD' hS'
  set D : EuclideanSpace ℝ (Fin (2 + 1)) :=
    mfderiv 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) (fun t => Ψ (t, p.pt)) v 1
  set S : EuclideanSpace ℝ (Fin (2 + 1)) :=
    mfderiv (𝓡 2) (𝓡∂ (2 + 1)) (fun y => Ψ (v, y)) p.pt p.vec
  set D' : EuclideanSpace ℝ (Fin (2 + 1)) :=
    mfderiv 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) (fun t => Ψ' (t, p.pt)) v' 1
  set S' : EuclideanSpace ℝ (Fin (2 + 1)) :=
    mfderiv (𝓡 2) (𝓡∂ (2 + 1)) (fun y => Ψ' (v', y)) p.pt p.vec
  replace htan : L D = d • D' := htan
  replace hnor : L S = b • S' + k • D' := hnor
  ext z
  constructor
  · rintro ⟨_, ⟨α, hα, β, hβ, c, rfl⟩, rfl⟩
    refine ⟨α * d, mul_pos hα hd, β * b, mul_pos hβ hb, β * k + c * d,
      figurePoint_ext hpt ?_ ?_ _⟩
    · show L ((α * outward p.positive) • D) = (α * d * outward p.positive) • D'
      rw [map_smul, htan, smul_smul]
      exact congrArg (· • D') (by ring)
    · show L (β • S + c • D) = (β * b) • S' + (β * k + c * d) • D'
      rw [map_add, map_smul, map_smul, htan, hnor]
      simp only [smul_add, smul_smul, add_smul]
      abel
  · rintro ⟨α, hα, β, hβ, c, rfl⟩
    refine ⟨_, ⟨α / d, div_pos hα hd, β / b, div_pos hβ hb, (c - β / b * k) / d, rfl⟩,
      figurePoint_ext hpt ?_ ?_ _⟩
    · show L ((α / d * outward p.positive) • D) = (α * outward p.positive) • D'
      rw [map_smul, htan, smul_smul]
      exact congrArg (· • D') (by field_simp)
    · show L ((β / b) • S + ((c - β / b * k) / d) • D) = β • S' + c • D'
      rw [map_add, map_smul, map_smul, htan, hnor, smul_add, smul_smul, smul_smul, smul_smul,
        div_mul_cancel₀ _ hb.ne', div_mul_cancel₀ _ hd.ne', sub_smul]
      abel

variable [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {S S' : DecoratedSurface C} {W : BordismB S.surface S'.surface}

/-- A collar self-map which keeps the lines over the marked points, with positive effect on the
framings, fixes the figure of a graph which is straight in a part of the collar containing the
support of the map. -/
theorem figure_map_collarMapDiffeomorph (T : CobordismGraph (S := S) (S' := S') W)
    {c : EuclideanHalfSpace 1 × F.carrier → W.carrier} {top : Bool} {P : Set (MarkedPoint C F)}
    {ε : ℝ} (hS : T.IsStraightBelow c top P ε)
    (hc : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ (2 + 1)) ∞ c) (hinj : Injective c)
    (Γ : (EuclideanHalfSpace 1 × F.carrier) ≃ₘ^∞⟮(𝓡∂ 1).prod (𝓡 2), (𝓡∂ 1).prod (𝓡 2)⟯
      (EuclideanHalfSpace 1 × F.carrier)) {R : ℝ} (hR : R < ε)
    (hfar : ∀ q : EuclideanHalfSpace 1 × F.carrier, R ≤ halfLineCoord q.1 → Γ q = q)
    (hΓ0 : ∀ x, Γ (halfLineMk 0, x) = (halfLineMk 0, x))
    (hline : ∀ p ∈ P, ∀ t, 0 ≤ t → (Γ (halfLineMk t, p.pt)).2 = p.pt)
    (hframe : ∀ p ∈ P, ∀ t, 0 < t → ∃ b > (0 : ℝ),
      (mfderiv (𝓡 2) (𝓡 2) (fun y => (Γ (halfLineMk t, y)).2) p.pt p.vec :
        EuclideanSpace ℝ (Fin 2)) = b • (p.vec : EuclideanSpace ℝ (Fin 2))) :
    T.figure.map (collarMapDiffeomorph hc hinj Γ hfar) = T.figure := by
  set j : W.carrier → W.carrier := ⇑(collarMapDiffeomorph hc hinj Γ hfar) with hjdef
  have hjc : ∀ q, j (c q) = c (Γ q) := fun q => collarMap_apply hinj Γ q
  have hfix : ∀ w, w ∉ c '' {q | halfLineCoord q.1 ≤ R} → j w = w := fun w hw =>
    collarMap_of_notMem_image hinj hfar hw
  have hout : ∀ w, w ∉ c '' {q | halfLineCoord q.1 < ε} →
      w ∉ c '' {q | halfLineCoord q.1 ≤ R} := fun w hw ⟨q, hq, e⟩ =>
    hw ⟨q, show halfLineCoord q.1 < ε from lt_of_le_of_lt hq hR, e⟩
  have hσ : ∀ x : ℝ, -outward top * (-outward top * x) = x := outward_mul_self top
  -- the motion along a line over a marked point
  have hkey : ∀ p ∈ P, ∀ u ∈ Ioo (0 : ℝ) ε,
      halfLineCoord (Γ (halfLineMk u, p.pt)).1 ∈ Ioo (0 : ℝ) ε ∧
      (fun z => (⟨j z.1, mfderiv (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) j z.1 z.2.1,
        mfderiv (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) j z.1 z.2.2.1, z.2.2.2⟩ :
        Σ x : W.carrier, TangentSpace (𝓡∂ (2 + 1)) x × TangentSpace (𝓡∂ (2 + 1)) x × C)) ''
        coreFigure (collarLine c top) p (-outward top * u) =
      coreFigure (collarLine c top) p
        (-outward top * halfLineCoord (Γ (halfLineMk u, p.pt)).1) := by
    intro p hp u hu
    set α : ℝ → ℝ := fun t => halfLineCoord (Γ (halfLineMk t, p.pt)).1
    have hαc : Continuous α := continuous_halfLineCoord.comp (continuous_fst.comp
      (Γ.continuous.comp (continuous_halfLineMk.prodMk continuous_const)))
    have hmono : StrictMonoOn α (Ici 0) := strictMonoOn_of_deriv_pos (convex_Ici 0)
      hαc.continuousOn (by
        rw [interior_Ici]
        intro t ht
        obtain ⟨d, hd, hder, -⟩ := exists_deriv_along_line Γ (hΓ0 p.pt) (hline p hp) ht
        rwa [hder.deriv])
    have hα0 : α 0 = 0 := by
      simp only [α, hΓ0]
      exact halfLineCoord_mk_of_nonneg le_rfl
    have hαfar : ∀ t, 0 ≤ t → R ≤ t → α t = t := fun t ht ht' => by
      simp only [α]
      rw [hfar _ (show R ≤ halfLineCoord (halfLineMk t) by
        rwa [halfLineCoord_mk_of_nonneg ht])]
      exact halfLineCoord_mk_of_nonneg ht
    set u' : ℝ := α u
    have hu' : u' ∈ Ioo (0 : ℝ) ε := by
      refine ⟨hα0 ▸ hmono self_mem_Ici hu.1.le hu.1, ?_⟩
      calc α u < α ε := hmono hu.1.le (hu.1.trans hu.2).le hu.2
        _ = ε := hαfar ε (hu.1.trans hu.2).le hR.le
    have hΓu : Γ (halfLineMk u, p.pt) = (halfLineMk u', p.pt) :=
      Prod.ext (halfLineMk_coord _).symm (hline p hp u hu.1.le)
    obtain ⟨d, hd, -, hval⟩ := exists_deriv_along_line Γ (hΓ0 p.pt) (hline p hp) hu.1
    obtain ⟨b, hb, hfr⟩ := hframe p hp u hu.1
    rw [snd_mfderiv_face (f := Γ) (Γ.mdifferentiable (by simp) _) p.vec] at hfr
    set G : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 2) →L[ℝ]
        EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 2) :=
      mfderiv ((𝓡∂ 1).prod (𝓡 2)) ((𝓡∂ 1).prod (𝓡 2)) Γ (halfLineMk u, p.pt)
    set wp : EuclideanSpace ℝ (Fin 2) := p.vec
    obtain ⟨k₀, hG2⟩ : ∃ k₀ : ℝ, G ((0 : EuclideanSpace ℝ (Fin 1)), wp) =
        b • ((0 : EuclideanSpace ℝ (Fin 1)), wp) +
          k₀ • (halfAxis, (0 : EuclideanSpace ℝ (Fin 2))) := by
      refine ⟨(G ((0 : EuclideanSpace ℝ (Fin 1)), wp)).1 0, Prod.ext ?_ ?_⟩
      · simpa using eq_smul_halfAxis (G ((0 : EuclideanSpace ℝ (Fin 1)), wp)).1
      · simp only [Prod.snd_add, Prod.smul_snd, smul_zero, add_zero]
        exact hfr
    set K : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 2) →L[ℝ]
        EuclideanSpace ℝ (Fin (2 + 1)) :=
      mfderiv ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ (2 + 1)) c (halfLineMk u, p.pt)
    set K' : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 2) →L[ℝ]
        EuclideanSpace ℝ (Fin (2 + 1)) :=
      mfderiv ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ (2 + 1)) c (halfLineMk u', p.pt)
    set L : EuclideanSpace ℝ (Fin (2 + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (2 + 1)) :=
      mfderiv (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) j (c (halfLineMk u, p.pt))
    have hcd : ∀ y, MDifferentiableAt ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ (2 + 1)) c y :=
      fun y => (hc y).mdifferentiableAt (by simp)
    have hLK : ∀ w, L (K w) = K' (G w) := by
      intro w
      have h1 := mfderiv_comp (I' := 𝓡∂ (2 + 1)) (halfLineMk u, p.pt)
        ((collarMapDiffeomorph hc hinj Γ hfar).mdifferentiable (by simp) _)
        (hcd (halfLineMk u, p.pt))
      have h2 : ((collarMapDiffeomorph hc hinj Γ hfar : W.carrier → W.carrier) ∘ c) = c ∘ Γ :=
        funext hjc
      rw [h2, mfderiv_comp (halfLineMk u, p.pt) (hcd _) (Γ.mdifferentiable (by simp) _)] at h1
      refine (congrArg (fun M : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 2) →L[ℝ]
        EuclideanSpace ℝ (Fin (2 + 1)) => M w) h1).symm.trans ?_
      exact congrArg (fun y => (mfderiv ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ (2 + 1)) c y (G w) :
        EuclideanSpace ℝ (Fin (2 + 1)))) hΓu
    have hs1 : 0 < -outward top * (-outward top * u) := by rw [hσ]; exact hu.1
    have hs2 : 0 < -outward top * (-outward top * u') := by rw [hσ]; exact hu'.1
    refine ⟨hu', image_coreFigure_of_mfderiv (d := d) (b := b)
      (k := k₀ * -outward top) hd hb
      (D := (-outward top) • K (halfAxis, 0)) (S := K ((0 : EuclideanSpace ℝ (Fin 1)), wp))
      (D' := (-outward top) • K' (halfAxis, 0)) (S' := K' ((0 : EuclideanSpace ℝ (Fin 1)), wp))
      ?_ ?_ ?_ ?_ ?_ ?_ ?_⟩
    · refine ((mfderiv_collarLine hs1 (hcd _)).trans ?_).symm
      rw [hσ]
      rfl
    · refine ((mfderiv_face_slice (f := c) (a := halfLineMk (-outward top * (-outward top * u)))
        (x := p.pt) (hcd _) p.vec).trans ?_).symm
      rw [hσ]
      rfl
    · refine ((mfderiv_collarLine hs2 (hcd _)).trans ?_).symm
      rw [hσ]
      rfl
    · refine ((mfderiv_face_slice (f := c) (a := halfLineMk (-outward top * (-outward top * u')))
        (x := p.pt) (hcd _) p.vec).trans ?_).symm
      rw [hσ]
      rfl
    · show j (c (halfLineMk (-outward top * (-outward top * u)), p.pt)) =
        c (halfLineMk (-outward top * (-outward top * u')), p.pt)
      rw [hσ, hσ, hjc, hΓu]
    · show mfderiv (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) j
        (c (halfLineMk (-outward top * (-outward top * u)), p.pt)) _ = _
      rw [hσ]
      show L ((-outward top) • K (halfAxis, 0)) = d • ((-outward top) • K' (halfAxis, 0))
      rw [map_smul, hLK, show G (halfAxis, 0) = (d • halfAxis, (0 : EuclideanSpace ℝ (Fin 2)))
        from hval, show ((d • halfAxis, (0 : EuclideanSpace ℝ (Fin 2))) :
          EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 2)) = d • (halfAxis, 0) by simp,
        map_smul, smul_comm]
    · show mfderiv (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) j
        (c (halfLineMk (-outward top * (-outward top * u)), p.pt)) _ = _
      rw [hσ]
      show L (K _) = _
      rw [hLK, hG2, map_add, map_smul, map_smul, smul_smul, mul_assoc,
        show -outward top * -outward top = 1 by simpa using hσ 1, mul_one]
  -- the figure
  refine Prod.ext ?_ ?_
  · show _ '' T.figure.1 = T.figure.1
    set f := fun z : Σ x : W.carrier,
        TangentSpace (𝓡∂ (2 + 1)) x × TangentSpace (𝓡∂ (2 + 1)) x × C =>
      (⟨j z.1, mfderiv (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) j z.1 z.2.1,
        mfderiv (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) j z.1 z.2.2.1, z.2.2.2⟩ :
        Σ x : W.carrier, TangentSpace (𝓡∂ (2 + 1)) x × TangentSpace (𝓡∂ (2 + 1)) x × C) with hf
    change f '' T.figure.1 = T.figure.1
    have hstrip : f '' {z ∈ T.figure.1 | z.1 ∈ c '' {q | halfLineCoord q.1 < ε}} =
        {z ∈ T.figure.1 | z.1 ∈ c '' {q | halfLineCoord q.1 < ε}} := by
      rw [hS.2.1]
      ext z
      constructor
      · rintro ⟨z₀, hz₀, rfl⟩
        obtain ⟨p, hp, v, hv, hz⟩ := mem_ribbonsOver_iff.1 hz₀
        obtain ⟨hmem, himg⟩ := hkey p hp _ (show -outward top * v ∈ Ioo 0 ε from hv)
        rw [hσ v] at himg
        refine mem_ribbonsOver_iff.2 ⟨p, hp, _, ?_, himg.subset (mem_image_of_mem _ hz)⟩
        rw [mem_ofPred_eq, hσ]
        exact hmem
      · intro hz'
        obtain ⟨p, hp, v, hv, hz⟩ := mem_ribbonsOver_iff.1 hz'
        have hv' : -outward top * v ∈ Ioo (0 : ℝ) ε := hv
        have hαc : Continuous fun t => halfLineCoord (Γ (halfLineMk t, p.pt)).1 :=
          continuous_halfLineCoord.comp (continuous_fst.comp
            (Γ.continuous.comp (continuous_halfLineMk.prodMk continuous_const)))
        have hε0 : 0 ≤ ε := (hv'.1.trans hv'.2).le
        obtain ⟨u, hu, e⟩ := intermediate_value_Ioo hε0 hαc.continuousOn
          (show -outward top * v ∈ Ioo _ _ by
            rw [hΓ0, halfLineCoord_mk_of_nonneg le_rfl, hfar _ (show R ≤ halfLineCoord
              (halfLineMk ε) by rw [halfLineCoord_mk_of_nonneg hε0]; exact hR.le),
              halfLineCoord_mk_of_nonneg hε0]
            exact hv')
        obtain ⟨-, himg⟩ := hkey p hp u hu
        rw [show halfLineCoord (Γ (halfLineMk u, p.pt)).1 = -outward top * v from e, hσ] at himg
        obtain ⟨z₀, hz₀, hz₀'⟩ := himg.ge hz
        refine ⟨z₀, mem_ribbonsOver_iff.2 ⟨p, hp, _, ?_, hz₀⟩, hz₀'⟩
        rw [mem_ofPred_eq, hσ]
        exact hu
    have hrest : ∀ z ∈ T.figure.1, z.1 ∉ c '' {q | halfLineCoord q.1 < ε} → f z = z := by
      intro z _ hz
      refine BordismFigure.map_point_eq_self z ?_
      filter_upwards [(isClosed_image_halfLineCoord_le hc.contMDiff.continuous R).isOpen_compl.mem_nhds
        (hout _ hz)] with w hw
      exact hfix w hw
    refine Subset.antisymm ?_ fun z hz => ?_
    · rintro _ ⟨z, hz, rfl⟩
      by_cases h : z.1 ∈ c '' {q | halfLineCoord q.1 < ε}
      · exact (hstrip.subset (mem_image_of_mem f ⟨hz, h⟩)).1
      · rwa [hrest z hz h]
    · by_cases h : z.1 ∈ c '' {q | halfLineCoord q.1 < ε}
      · obtain ⟨z₀, hz₀, e⟩ := hstrip.ge ⟨hz, h⟩
        exact ⟨z₀, hz₀.1, e⟩
      · exact ⟨z, hz, hrest z hz h⟩
  · show _ '' T.figure.2 = T.figure.2
    have hcp : ∀ w ∈ T.figure.2, j ∘ w.1 = w.1 := fun w hw => funext fun r =>
      hfix _ (hout _ fun h => Set.disjoint_left.1 (hS.2.2 w hw) ⟨r, rfl⟩ h)
    conv_rhs => rw [← image_id' T.figure.2]
    exact image_congr fun w hw => Prod.ext (hcp w hw) rfl

end DefectTQFT

end
