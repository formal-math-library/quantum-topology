/-
The doubly pointed diagram of a completed side flow.
-/
import Canon.Bridge.Proofs.Sutured.IsolatedFlow.Closing.Transverse
import Canon.Lemmas.FloerAnalysis.Diag.Proofs.DiagramExistence
import Canon.Lemmas.FloerAnalysis.Diag.Proofs.KnotExistence
import Canon.Lemmas.LinearAlgebra.Orientation.ProdBasis

/-!
# The diagram on a middle surface of a completed flow

The cores of the middle surface with the feet of the two arcs of the knot form a diagram of the
knot; with a complex structure of the induced orientation it is a reading of the flow.

## Main results

* `Canon.Sutured.FilledFlow.exists_reading`
-/

noncomputable section

open Set Filter Function Module
open scoped Manifold ContDiff Topology

namespace Canon.Sutured.FilledFlow

open FloerAnalysis FloerAnalysis.Diag Floer.Heegaard

attribute [local instance] PointedHeegaardDiagram.topologicalSpace
  PointedHeegaardDiagram.compactSpace PointedHeegaardDiagram.t2Space
  PointedHeegaardDiagram.chartedSpace PointedHeegaardDiagram.isManifold

variable {M : ClosedOrientedManifold 3} {K : Knot.Link (𝓡 3) M.carrier 1} {h s : M.carrier → ℝ}
  {F : SideFlow (Manifold.Orientation.ofOther M.orientation) h s} (G : FilledFlow K F)

/-- A complex frame of the surface followed by the field is positive, when the collar keeps the
product orientation. -/
theorem exists_frame {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
    [IsManifold 𝓘(ℝ, ℂ) ∞ S] (Φ : S ≃ₘ⟮𝓘(ℝ, ℂ), 𝓡 2⟯ G.middle.surface.carrier)
    {oS : Manifold.Orientation 𝓘(ℝ, ℂ) S}
    {oX : Manifold.Orientation (𝓡 2) G.middle.surface.carrier}
    (hoS : ∀ x, oS.toFun x =
      (Complex.basisOneI.reindex (finCongr Complex.finrank_real_complex.symm)).orientation)
    (hΦ : oS.Preserves oX Φ)
    (hC : (oX.prod lineOrientation).Preserves (Manifold.Orientation.ofOther M.orientation)
      G.middle.collar) (p : S) :
    ∃ b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3)))) ℝ
      (TangentSpace (𝓡 3) (G.middle.collar (Φ p, 0))),
    (∀ k, b k =
      ![mfderiv 𝓘(ℝ, ℂ) (𝓡 3) (fun q => G.middle.collar (Φ q, 0)) p (1 : ℂ),
        mfderiv 𝓘(ℝ, ℂ) (𝓡 3) (fun q => G.middle.collar (Φ q, 0)) p Complex.I,
        G.flow.field (G.middle.collar (Φ p, 0))] (Fin.cast finrank_euclideanSpace_fin k)) ∧
      b.orientation =
        (Manifold.Orientation.ofOther M.orientation).toFun (G.middle.collar (Φ p, 0)) := by
  set C : S × ℝ → M.carrier := G.middle.collar ∘ Prod.map Φ id with hCdef
  have hP : (oS.prod lineOrientation).Preserves (oX.prod lineOrientation) (Prod.map Φ id) :=
    fun q => (hΦ q.1).prodMap (Manifold.Orientation.preservesAt_id _ q.2)
      (Φ.contMDiff.mdifferentiable (by simp) _) mdifferentiableAt_id
  have hΦd : MDifferentiableAt (𝓘(ℝ, ℂ).prod 𝓘(ℝ)) ((𝓡 2).prod 𝓘(ℝ)) (Prod.map Φ id) (p, (0 : ℝ)) :=
    (Φ.prodCongr (Diffeomorph.refl 𝓘(ℝ) ℝ ∞)).contMDiff.mdifferentiable (by simp) _
  have hCd := G.middle.isLocalDiffeomorph.contMDiff.mdifferentiable (by simp) (Φ p, (0 : ℝ))
  obtain ⟨A, hA, hAo⟩ : (oS.prod lineOrientation).PreservesAt
      (Manifold.Orientation.ofOther M.orientation) C (p, 0) :=
    Manifold.Orientation.PreservesAt.comp (hC _) (hP (p, 0)) hCd hΦd
  set A' : (ℂ × ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 3) := A
  set c : Basis (Fin (finrank ℝ (ℂ × ℝ))) ℝ (ℂ × ℝ) :=
    ((Complex.basisOneI.prod (Basis.singleton (Fin 1) ℝ)).reindex finSumFinEquiv).reindex
      (finCongr (show 2 + 1 = finrank ℝ (ℂ × ℝ) by simp))
  have hco : (oS.prod lineOrientation).toFun (p, 0) = c.orientation := by
    rw [Manifold.Orientation.prod_toFun, hoS]
    exact Orientation.prod_reindex_orientation Complex.finrank_real_complex (finrank_self ℝ) _ _ _
  refine ⟨(c.map A').reindex (finCongr A'.finrank_eq), fun k => ?_, ?_⟩
  · have hd : mfderiv 𝓘(ℝ, ℂ) (𝓡 3) (fun q => G.middle.collar (Φ q, 0)) p =
        (mfderiv (𝓘(ℝ, ℂ).prod 𝓘(ℝ)) (𝓡 3) C (p, 0)).comp
          ((ContinuousLinearMap.id ℝ ℂ).prod 0) :=
      ((((hCd.comp (p, (0 : ℝ)) hΦd :
        MDifferentiableAt (𝓘(ℝ, ℂ).prod 𝓘(ℝ)) (𝓡 3) C (p, 0)).hasMFDerivAt).comp p
        ((hasMFDerivAt_id (I := 𝓘(ℝ, ℂ)) p).prodMk
          (hasMFDerivAt_const (I := 𝓘(ℝ, ℂ)) (I' := 𝓘(ℝ)) (0 : ℝ) p)))).mfderiv
    have hdC : mfderiv (𝓘(ℝ, ℂ).prod 𝓘(ℝ)) (𝓡 3) C (p, 0) =
        (mfderiv ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) G.middle.collar (Φ p, 0)).comp
          (mfderiv (𝓘(ℝ, ℂ).prod 𝓘(ℝ)) ((𝓡 2).prod 𝓘(ℝ)) (Prod.map Φ id) (p, (0 : ℝ))) :=
      mfderiv_comp (p, (0 : ℝ)) hCd hΦd
    have hmap : mfderiv (𝓘(ℝ, ℂ).prod 𝓘(ℝ)) ((𝓡 2).prod 𝓘(ℝ)) (Prod.map Φ id) (p, (0 : ℝ))
        ((0 : ℂ), (1 : ℝ)) = ((0 : EuclideanSpace ℝ (Fin 2)), (1 : ℝ)) := by
      rw [mfderiv_prodMap (Φ.contMDiff.mdifferentiable (by simp) _) mdifferentiableAt_id,
        mfderiv_id]
      exact Prod.ext (map_zero (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) Φ p)) rfl
    have hfield : A' ((0 : ℂ), (1 : ℝ)) = G.flow.field (G.middle.collar (Φ p, 0)) :=
      ((hA ((0 : ℂ), (1 : ℝ))).trans ((DFunLike.congr_fun hdC _).trans
        (congrArg (mfderiv ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) G.middle.collar (Φ p, 0)) hmap))).trans
        (G.middle.differential_collar_vertical (Φ p, 0))
    have hval : ∀ v : ℂ, A' (v, 0) =
        mfderiv 𝓘(ℝ, ℂ) (𝓡 3) (fun q => G.middle.collar (Φ q, 0)) p v := fun v =>
      (hA (v, 0)).trans (DFunLike.congr_fun hd v).symm
    have hc : ∀ l : Fin 3, c (Fin.cast (show 3 = finrank ℝ (ℂ × ℝ) by simp) l) =
        ![((1 : ℂ), (0 : ℝ)), (Complex.I, (0 : ℝ)), ((0 : ℂ), (1 : ℝ))] l := by
      intro l
      fin_cases l <;> simp [c, finSumFinEquiv, Fin.addCases]
    obtain ⟨l, rfl⟩ : ∃ l : Fin 3, Fin.cast finrank_euclideanSpace_fin.symm l = k :=
      ⟨Fin.cast finrank_euclideanSpace_fin k, by simp⟩
    have hl : ((c.map A').reindex (finCongr A'.finrank_eq))
        (Fin.cast finrank_euclideanSpace_fin.symm l) =
        A' (![((1 : ℂ), (0 : ℝ)), (Complex.I, (0 : ℝ)), ((0 : ℂ), (1 : ℝ))] l) := by
      rw [Basis.reindex_apply, Basis.map_apply, ← hc]
      rfl
    refine hl.trans ?_
    fin_cases l
    exacts [hval 1, hval Complex.I, hfield]
  · refine Eq.trans ?_ hAo
    refine (Basis.orientation_reindex (c.map A') _).trans
      (congrArg (Orientation.reindex ℝ (EuclideanSpace ℝ (Fin 3)) (finCongr A'.finrank_eq)) ?_)
    exact (Basis.orientation_map c A').trans
      (congrArg (Orientation.map (Fin (finrank ℝ (ℂ × ℝ))) A') hco.symm)

/-- A completed flow with a saddle has a reading, which is a diagram of the knot with data for
holomorphic discs. -/
theorem exists_reading [ConnectedSpace M.carrier] (hh : Continuous h) (hsize : 0 < F.size) :
    ∃ (D : PointedDiagram) (z : Fin D.k → D.Surface),
      D.IsKnotDiagramOf (Manifold.Orientation.ofOther M.orientation) z K ∧
        Nonempty (G.Reading D z) ∧ Nonempty (AnalyticData D) := by
  obtain ⟨B⟩ := G.middle.nonempty_saddleBands
  obtain ⟨B'⟩ := G.middle.reverse.nonempty_saddleBands
  have hlow : Injective F.low := fun i j e => Sum.inl_injective (F.injective e)
  have hhigh : Injective F.high := fun i j e => Sum.inr_injective (F.injective e)
  let e : Fin F.size ≃ G.flow.zeros 1 :=
    (Equiv.ofInjective F.low hlow).trans (Equiv.setCongr G.zeros_one.symm)
  let e' : Fin F.size ≃ G.flow.reverse.zeros 1 :=
    ((Equiv.ofInjective F.high hhigh).trans (Equiv.setCongr G.zeros_two.symm)).trans
      (Equiv.subtypeEquivRight fun x => by
        rw [show G.flow.reverse.zeros 1 = G.flow.zeros 2 from
          G.flow.toLinearZeroFlow.reverse_zeros (show 1 ≤ 3 by omega)]
        exact Iff.rfl)
  let P := B.diagram B' e e' (fun i j => G.isTransverse_core hh B B' (e i) (e' j))
    (G.middle.upperFoot (K.toCircle 0))
    (fun i => G.middle.notMem_comingFrom_of_eq_foot G.carries (Or.inl rfl) (e i).2)
    (fun j => G.middle.notMem_reverse_comingFrom_of_eq_foot G.carries (Or.inl rfl) (e' j).2)
  let z₀ : Fin P.numBasepoints → P.surface := fun _ => G.middle.lowerFoot (K.toCircle 0)
  have hz : ∀ i, z₀ i ∈ P.curves.complement := fun i => by
    rintro (hm | hm) <;> obtain ⟨j, hj⟩ := mem_iUnion.1 hm
    · exact G.middle.notMem_comingFrom_of_eq_foot G.carries (Or.inr rfl) (e j).2
        ((B.range_core (e j)).le hj)
    · exact G.middle.notMem_reverse_comingFrom_of_eq_foot G.carries (Or.inr rfl) (e' j).2
        ((B'.range_core (e' j)).le hj)
  let i₀ : Fin P.numBasepoints := ⟨0, P.numBasepoints_pos⟩
  obtain ⟨oX, a, b, hd, -, hK, ha, hb⟩ :=
    exists_isSmoothDiagram_isKnotDiagram_of_middleSurface
      (Manifold.Orientation.ofOther M.orientation) (Diffeomorph.refl (𝓡 3) M.carrier ∞) K
      (K' := K.toCircle 0) (fun θ => (K.toCircle_exp 0 θ).symm) P z₀ rfl hz G.middle G.carries
      (Diffeomorph.refl (𝓡 2) G.middle.surface.carrier ∞) e e'
      (fun i => (image_id _).trans (HeegaardFlow.MiddleSurface.SaddleBands.diagram_alpha i))
      (fun j => (image_id _).trans (HeegaardFlow.MiddleSurface.SaddleBands.diagram_beta j))
      i₀ rfl rfl
  obtain ⟨S, _, _, _, _, _, _, _, oS, Φ, hoS, -, hΦ, -⟩ :=
    exists_generic_complexStructure hd.isOfType oX (finite_empty (α := P.surface))
  have hpos : 0 < P.genus + 1 - 1 := hsize
  refine ⟨hd.toPointedDiagram hoS hΦ hpos, Φ.symm ∘ ![z₀ i₀], hd.isKnotDiagramOf hoS hΦ hpos hK,
    ⟨{ foot := Φ
       lowIndex := Equiv.refl (Fin F.size)
       highIndex := Equiv.refl (Fin F.size)
       k_eq := rfl
       lower_eq := fun i => ?_
       upper_eq := fun i => ?_
       w_eq := fun (m : Fin 1) => ?_
       z_eq := fun (m : Fin 1) => ?_
       frame := fun p => G.exists_frame Φ hoS hΦ hd.preserves p }⟩, nonempty_analyticData _⟩
  · show Φ '' range (Φ.symm ∘ a i) = _
    simp only [range_comp, image_image, Diffeomorph.apply_symm_apply, image_id']
    exact (ha i).trans (HeegaardFlow.MiddleSurface.SaddleBands.diagram_alpha _)
  · show Φ '' range (Φ.symm ∘ b i) = _
    simp only [range_comp, image_image, Diffeomorph.apply_symm_apply, image_id']
    exact (hb i).trans (HeegaardFlow.MiddleSurface.SaddleBands.diagram_beta _)
  · show Φ (Φ.symm (![P.curves.base i₀] m)) = _
    rw [Φ.apply_symm_apply, Subsingleton.elim m (0 : Fin 1)]
    rfl
  · show Φ (Φ.symm (![z₀ i₀] m)) = _
    rw [Φ.apply_symm_apply, Subsingleton.elim m (0 : Fin 1)]
    rfl

end Canon.Sutured.FilledFlow

end
