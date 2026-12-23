/-
The canonical correspondence of Euler structures read in the other part of the library.
-/
import Canon.Bridge.Proofs.CGP.Torsion.Correspondence.Cells
import Canon.Bridge.Proofs.CGP.Torsion.Correspondence.Field
import Canon.Bridge.Proofs.CGP.Torsion.Correspondence.Spider
import Canon.Lemmas.EulerStructure.CanonicalBall

/-!
# Turaev's correspondence in the other part of the library

When a combinatorial and a smooth Euler structure correspond, on a copy of the manifold a spider
in a ball and the copy of a representative field correspond in the sense of the other part of the library,
and the spider presents the image of the combinatorial structure in the CW structure of the
triangulation.

## Main definitions

* `TriangulationB.copyCell`: the cells of the two CW structures.

## Main results

* `TriangulationB.exists_spider_cwComplex`: the spider on the manifold.
* `TriangulationB.exists_eulerChain_cwComplex`: the image in the structure of the triangulation.
* `SmoothEulerStructure.IsCanonical.exists_corresponds_otherCopy`,
  `SmoothEulerStructure.IsCanonical.exists_corresponds`: the data of the other part of the library.
-/

noncomputable section

universe u

open Set Metric Topology AlgebraicTopology CategoryTheory
open scoped Manifold ContDiff

variable {M : Type u} [TopologicalSpace M] {N : Type} [TopologicalSpace N]

/-- The cells of the CW structure of a triangulation and of its copy. -/
def TriangulationB.copyCell (T : TriangulationB M) (e : N ≃ₜ M) :
    (Σ n, ULift.{u} (T.Simplex n)) ≃ Σ n, ULift.{0} ((T.copy e).Simplex n) :=
  Equiv.sigmaCongrRight fun n =>
    (Equiv.ulift : ULift.{u} (T.Simplex n) ≃ T.Simplex n).trans Equiv.ulift.symm

namespace TriangulationB

open Topology.CWComplex

variable [T2Space M] {T : TriangulationB M}

/-- An Euler chain with its points at the barycentres, for a CW structure whose closed cells are
the closed simplices, is one for the CW structure of the triangulation, and every chain of the
latter with these points that differs from it by constant paths presents its image. -/
theorem exists_eulerChain_cwComplex [cw : CWComplex (univ : Set M)]
    [fin : RelCWComplex.Finite (univ : Set M)]
    (h₁ : ∀ n (i : RelCWComplex.cell (univ : Set M) n), ∃ t ∈ T.faces,
      t.card = n.succ ∧ CWComplex.closedCell n i = T.simplex t)
    (h₂ : ∀ t ∈ T.faces, ∃ (n : ℕ) (i : RelCWComplex.cell (univ : Set M) n),
      t.card = n.succ ∧ CWComplex.closedCell n i = T.simplex t)
    (ξ : EulerChain M) (hbary : ∀ (c : Σ n, RelCWComplex.cell (univ : Set M) n)
      (s : Finset (Fin T.numVertices)), s ∈ T.complex.faces →
        CWComplex.closedCell c.1 c.2 = T.simplex s → T.IsBarycentre s (ξ.point c)) :
    ∃ ξ₁ : @EulerChain M _ T.cwComplex T.finite_cwComplex,
      @EulerChain.chain M _ T.cwComplex T.finite_cwComplex ξ₁ = ξ.chain ∧
      (∀ c, @EulerChain.point M _ T.cwComplex T.finite_cwComplex ξ₁ c =
        T.barycentre c.2.down.1 c.2.down.2.1) ∧
      ∀ ξ₃ : @EulerChain M _ T.cwComplex T.finite_cwComplex,
        @EulerChain.point M _ T.cwComplex T.finite_cwComplex ξ₃ =
          @EulerChain.point M _ T.cwComplex T.finite_cwComplex ξ₁ →
        @EulerChain.chain M _ T.cwComplex T.finite_cwComplex ξ₃ = ξ.chain +
          @signedCellSum M _ T.cwComplex _ _ (fun c => simplexChain
            (ContinuousMap.const (stdSimplex ℝ (Fin 2))
              (@EulerChain.point M _ T.cwComplex T.finite_cwComplex ξ₁ c))) →
        @EulerStructure.IsSubdivisionImage M _ T.cwComplex cw T.finite_cwComplex fin
          (EulerStructure.mk ξ) (@EulerStructure.mk M _ T.cwComplex T.finite_cwComplex ξ₃) := by
  classical
  choose dim cel hcard hcel using fun c : Σ n, ULift.{u} (T.Simplex n) =>
    h₂ c.2.down.1 c.2.down.2.1
  have hdim : ∀ c, dim c = c.1 := fun c => by
    have := (hcard c).symm.trans c.2.down.2.2
    omega
  let π : (Σ n, ULift.{u} (T.Simplex n)) → Σ n, RelCWComplex.cell (univ : Set M) n :=
    fun c => ⟨dim c, cel c⟩
  have hπ : Function.Bijective π := by
    refine ⟨fun c c' hcc => ?_, fun ⟨n, i⟩ => ?_⟩
    · have hs : c.2.down.1 = c'.2.down.1 := eq_of_simplex_eq c.2.down.2.1
        c'.2.down.2.1 ((hcel c).symm.trans ((congrArg
          (fun a : Σ n, RelCWComplex.cell (univ : Set M) n => CWComplex.closedCell a.1 a.2)
            hcc).trans (hcel c')))
      obtain ⟨n, ⟨t⟩⟩ := c
      obtain ⟨n', ⟨t'⟩⟩ := c'
      obtain rfl : n = n' := by
        have := t.2.2
        rw [show t.1 = t'.1 from hs, t'.2.2] at this
        omega
      rw [Subtype.ext (show t.1 = t'.1 from hs)]
    · obtain ⟨s, hs, hsn, hns⟩ := h₁ n i
      refine ⟨⟨n, ULift.up ⟨s, hs, hsn⟩⟩, ?_⟩
      have ho := (openCell_eq_of_closedCell h₁ h₂ (cel ⟨n, ULift.up ⟨s, hs, hsn⟩⟩)
        hs (hcard ⟨n, ULift.up ⟨s, hs, hsn⟩⟩) (hcel ⟨n, ULift.up ⟨s, hs, hsn⟩⟩)).trans (openCell_eq_of_closedCell h₁ h₂ i hs hsn hns).symm
      refine CWComplex.eq_of_not_disjoint_openCell fun hd => ?_
      rw [← ho, disjoint_self, bot_eq_empty] at hd
      exact (RelCWComplex.openCell_nonempty _ _).ne_empty hd
  have hpt : ∀ c, ξ.point (π c) = T.barycentre c.2.down.1 c.2.down.2.1 := fun c => by
    obtain ⟨y, hy, hy'⟩ := hbary (π c) c.2.down.1 c.2.down.2.1 (hcel c)
    rw [← hy']
    exact congrArg T.toHomeomorph (Subtype.ext (funext hy))
  refine ⟨@EulerChain.mk M _ T.cwComplex T.finite_cwComplex ξ.chain (ξ.point ∘ π)
    (fun c => by
      rw [Function.comp_apply, hpt]
      exact Simplex.barycentre_mem_openCell c.2.down)
    (ξ.d_chain.trans ?_), rfl, hpt, fun ξ₃ hp hc => ⟨isSubdivision_cwComplex h₁ h₂, ξ, ξ₃, _,
      rfl, rfl, fun c => ⟨π c, ?_, rfl, (congrFun hp c).symm⟩, hc⟩⟩
  · exact (finsum_eq_of_bijective π hπ fun c => by
      show ((-1 : ℤ) ^ c.1) • _ = ((-1 : ℤ) ^ (π c).1) • _
      rw [show (π c).1 = c.1 from hdim c]
      rfl).symm
  · rintro _ ⟨s, rfl⟩
    exact ξ.point_mem (π c)

omit [T2Space M] in
/-- An Euler chain of the CW structure of a triangulation carried by a contractible subset is
represented by a spider in it, and also by the chain plus constant paths. -/
theorem exists_spider_cwComplex {U : Set M} [ContractibleSpace U] {x : M} (hx : x ∈ U) :
    letI := T.cwComplex
    haveI := T.finite_cwComplex
    ∀ ξ : EulerChain M,
    (∃ ζ : (((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of ↥U)).X 1,
      ((((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).map (TopCat.ofHom
          (⟨Subtype.val, continuous_subtype_val⟩ : C(↥U, M)))).f 1).hom ζ = ξ.chain) →
    ∃ (ξ₂ ξ₃ : EulerChain M) (γ : ∀ c, Path x (ξ.point c)),
      ξ₂.point = ξ.point ∧ ξ₃.point = ξ.point ∧ EulerStructure.mk ξ₂ = EulerStructure.mk ξ₃ ∧
      (∀ c t, γ c t ∈ U) ∧
      ξ₂.chain = signedCellSum (fun c => simplexChain ((γ c).toContinuousMap.comp
        ⟨stdSimplexHomeomorphUnitInterval, stdSimplexHomeomorphUnitInterval.continuous⟩)) ∧
      ξ₃.chain = ξ.chain + signedCellSum (fun c => simplexChain
        (ContinuousMap.const (stdSimplex ℝ (Fin 2)) (ξ.point c))) := by
  let := T.cwComplex
  have := T.finite_cwComplex
  intro ξ hζ
  obtain ⟨γ, hγ, w, hw⟩ := ξ.exists_spider_in hx hζ
  let ξ₂ : EulerChain M :=
    { chain := signedCellSum fun c => simplexChain ((γ c).toContinuousMap.comp
        ⟨stdSimplexHomeomorphUnitInterval, stdSimplexHomeomorphUnitInterval.continuous⟩)
      point := ξ.point
      point_mem := ξ.point_mem
      d_chain := by
        rw [← ξ.d_chain]
        refine (eq_of_sub_eq_zero ?_).symm
        rw [← map_sub, ← hw, ← LinearMap.comp_apply, ← ModuleCat.hom_comp,
          HomologicalComplex.d_comp_d]
        rfl }
  let ξ₃ : EulerChain M :=
    { chain := ξ.chain + signedCellSum fun c => simplexChain
        (ContinuousMap.const (stdSimplex ℝ (Fin 2)) (ξ.point c))
      point := ξ.point
      point_mem := ξ.point_mem
      d_chain := by
        rw [map_add, d_signedCellSum_simplexChain]
        simp only [ContinuousMap.const_apply, sub_self, add_zero]
        exact ξ.d_chain }
  refine ⟨ξ₂, ξ₃, γ, rfl, rfl,
    Quot.sound (EulerChain.isQuotient_zero_of_sub_mem_range rfl ?_), hγ, rfl, rfl⟩
  have hc := signedCellSum_mem_range_d (X := M)
    (fun c => simplexChain (ContinuousMap.const (stdSimplex ℝ (Fin 2)) (ξ.point c)))
    fun c => ⟨_, (simplexChain_const_one _).symm⟩
  have := neg_mem (add_mem (⟨w, hw⟩ : _ ∈ LinearMap.range _) hc)
  convert this using 1
  show signedCellSum _ - (ξ.chain + _) = -(ξ.chain - _ + _)
  abel

end TriangulationB

namespace SmoothEulerStructure.IsCanonical

open Topology.CWComplex

variable [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [T2Space M]
  [ConnectedSpace M] [CompactSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N]

omit [ConnectedSpace M] [CompactSpace M] in
/-- A spider of the CW structure of a triangulation and a field, read on a copy. -/
theorem exists_corresponds_of_spider [Nonempty N] {T : TriangulationB M}
    (e : N ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ M) (hT : T.IsOfClass (𝓡 3) 1)
    {φ : EuclideanSpace ℝ (Fin 3) → M} (hφ : IsOpenEmbedding φ) {x : M} (hx : x ∈ φ '' ball 0 1)
    {u : ∀ x : M, TangentSpace (𝓡 3) x} (hu : IsRelativeVectorField (𝓡 3) u)
    (hfield : T.IsCanonicalFieldOn (𝓡 3) u (φ '' ball 0 1)ᶜ) :
    letI := T.cwComplex
    haveI := T.finite_cwComplex
    letI := (T.copy e.toHomeomorph).cwComplex
    haveI := (T.copy e.toHomeomorph).finite_cwComplex
    ∀ (ξ : @EulerChain M _ T.cwComplex T.finite_cwComplex)
      (γ : ∀ c, Path x (@EulerChain.point M _ T.cwComplex T.finite_cwComplex ξ c)),
    (∀ c, @EulerChain.point M _ T.cwComplex T.finite_cwComplex ξ c =
      T.barycentre c.2.down.1 c.2.down.2.1) → (∀ c t, γ c t ∈ φ '' ball 0 1) →
    @EulerChain.chain M _ T.cwComplex T.finite_cwComplex ξ =
      @signedCellSum M _ T.cwComplex _ _ (fun c => simplexChain ((γ c).toContinuousMap.comp
        ⟨stdSimplexHomeomorphUnitInterval, stdSimplexHomeomorphUnitInterval.continuous⟩)) →
    ∃ (s : Canon.EulerSpider N (e.symm x))
      (γ' : ∀ a : Σ n, Canon.Cell N n, Path (e.symm x) (Canon.cellCenter (X := N) a.1 a.2)),
      (T.otherCopy e hT).Corresponds s.eulerStructure (pullField e u hu) ∧
      (∀ a, Path.Homotopic.Quotient.mk (γ' a) = s.arc a) ∧
      @EulerChain.chain M _ T.cwComplex T.finite_cwComplex ξ =
        @signedCellSum M _ T.cwComplex _ _ (fun c => simplexChain
          (((γ' (T.copyCell e.toHomeomorph c)).map e.continuous).toContinuousMap.comp
            ⟨stdSimplexHomeomorphUnitInterval, stdSimplexHomeomorphUnitInterval.continuous⟩)) := by
  let := T.cwComplex
  have := T.finite_cwComplex
  intro ξ γ hpt hγ hchain
  have h0 := ξ.signedCellSum_one
  rw [signedCellSum_eq_finsum] at h0
  simp only [smul_eq_mul, mul_one] at h0
  have : T2Space N := e.toHomeomorph.symm.t2Space
  let := (T.copy e.toHomeomorph).cwComplex
  have := (T.copy e.toHomeomorph).finite_cwComplex
  have hcen : ∀ a, Canon.cellCenter (X := N) a.1 a.2 =
      e.symm (ξ.point ((T.copyCell e.toHomeomorph).symm a)) := fun ⟨n, ⟨t⟩⟩ => by
    rw [hpt]
    exact TriangulationB.cellFun_zero (T := T.copy e.toHomeomorph) t
  let γ' : ∀ a : Σ n, Canon.Cell N n, Path (e.symm x) (Canon.cellCenter (X := N) a.1 a.2) := fun a =>
    ((γ ((T.copyCell e.toHomeomorph).symm a)).map e.symm.continuous).cast rfl (hcen a)
  let s : Canon.EulerSpider N (e.symm x) :=
    { arc := fun a => Path.Homotopic.Quotient.mk (γ' a)
      sum_neg_one_pow :=
        (finsum_eq_of_bijective _ (T.copyCell e.toHomeomorph).bijective fun c => rfl).symm.trans
          h0 }
  refine ⟨s, γ', ?_, fun a => rfl, ?_⟩
  · refine ⟨⟨⟨Equiv.ofBijective (fun a => ⟨a.2.down.1, a.2.down.2.1⟩) ⟨?_, fun t => ?_⟩,
        fun a => ⟨a.2.down.2.2, TriangulationB.openCell_cwComplex a.2.down⟩⟩, fun a => ?_⟩,
      e.symm ∘ φ, e.symm x, s, e.symm.toHomeomorph.isOpenEmbedding.comp hφ, ?_, rfl,
      fun a => ⟨γ' a, rfl, fun t => ?_⟩, ?_⟩
    · rintro ⟨n, ⟨t⟩⟩ ⟨n', ⟨t'⟩⟩ htt
      have hs : t.1 = t'.1 := congrArg Subtype.val htt
      obtain rfl : n = n' := Nat.succ_injective (t.2.2.symm.trans ((congrArg Finset.card hs).trans
        t'.2.2))
      rw [Subtype.ext hs]
    · exact ⟨⟨t.1.card - 1, ULift.up ⟨t.1, t.2,
        (Nat.sub_add_cancel (Finset.card_pos.2 (T.nonempty_of_mem _ t.2))).symm⟩⟩, rfl⟩
    · exact ⟨⟨_, mem_biUnion a.2.down.2.1
        (TriangulationB.barycentre_mem_closedFace (T.nonempty_of_mem _ a.2.down.2.1))⟩,
        ⟨a.2.down.1, a.2.down.2.1, rfl⟩,
        (TriangulationB.cellFun_zero (T := T.copy e.toHomeomorph) a.2.down).symm⟩
    · rw [image_comp]
      exact mem_image_of_mem _ (image_mono ball_subset_closedBall hx)
    · rw [image_comp]
      exact mem_image_of_mem _ (image_mono ball_subset_closedBall (hγ _ t))
    · have hA : ∀ p : ↥((e.symm ∘ φ) '' closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1)ᶜ,
          (T.otherCopy e hT).stiefelField p = pullField e u hu p := fun p =>
        T.stiefelField_otherCopy_eq e hT hu hfield fun ⟨v, hv, hvp⟩ =>
          p.2 ⟨v, ball_subset_closedBall hv,
            (congrArg e.symm hvp).trans (e.symm_apply_apply _)⟩
      exact ⟨fun _ p => pullField e u hu p,
        (pullField e u hu).continuous_toFun.comp (continuous_subtype_val.comp continuous_snd),
        fun _ p => (pullField e u hu).ne_zero p, fun p => (hA p).symm, fun p => rfl⟩
  · rw [hchain]
    congr 1
    funext c
    congr 1
    ext t
    show γ c _ = e (e.symm (γ ((T.copyCell e.toHomeomorph).symm
      (T.copyCell e.toHomeomorph c)) _))
    rw [Equiv.symm_apply_apply, e.apply_symm_apply]

variable {T : TriangulationB M} [cw : CWComplex (univ : Set M)]
  [fin : RelCWComplex.Finite (univ : Set M)] {e' : EulerStructure M}
  {σ : SmoothEulerStructure (𝓡 3) M}

omit [CompactSpace M] in
/-- **The correspondence in the other part of the library.**  On a copy of the manifold a spider and the
copy of a representative field correspond on the copy of the triangulation, and the spider
presents the image of the combinatorial Euler structure in the CW structure of the
triangulation. -/
theorem exists_corresponds_otherCopy (h : SmoothEulerStructure.IsCanonical (𝓡 3) T e' σ)
    [Nonempty N]
    (e : N ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ M) :
    letI := (T.copy e.toHomeomorph).cwComplex
    haveI := (T.copy e.toHomeomorph).finite_cwComplex
    ∃ (u : ∀ x : M, TangentSpace (𝓡 3) x) (hu : IsRelativeVectorField (𝓡 3) u) (x : N)
      (s : Canon.EulerSpider N x)
      (ξ : @EulerChain M _ T.cwComplex T.finite_cwComplex)
      (γ : ∀ a : Σ n, Canon.Cell N n, Path x (Canon.cellCenter (X := N) a.1 a.2)),
      SmoothEulerStructure.mk u hu = σ ∧
      (T.otherCopy e h.1).Corresponds s.eulerStructure (pullField e u hu) ∧
      (∀ a, Path.Homotopic.Quotient.mk (γ a) = s.arc a) ∧
      @EulerChain.chain M _ T.cwComplex T.finite_cwComplex ξ =
        @signedCellSum M _ T.cwComplex _ _ (fun c => simplexChain
          (((γ (T.copyCell e.toHomeomorph c)).map e.continuous).toContinuousMap.comp
            ⟨stdSimplexHomeomorphUnitInterval, stdSimplexHomeomorphUnitInterval.continuous⟩)) ∧
      @EulerStructure.IsSubdivisionImage M _ T.cwComplex cw T.finite_cwComplex fin e'
        (@EulerStructure.mk M _ T.cwComplex T.finite_cwComplex ξ) := by
  obtain ⟨hT, h₁, h₂, ξ, rfl, hbary, φ, hφ, ⟨ζ, hζ⟩, u, hu, hσ, hfield⟩ :=
    isCanonical_iff_exists_ball.1 h
  obtain ⟨ξ₁, hc₁, hpt, himg⟩ := TriangulationB.exists_eulerChain_cwComplex h₁ h₂ ξ hbary
  have hU : ContractibleSpace ↥(φ '' ball (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    have := (convex_ball (0 : EuclideanSpace ℝ (Fin 3)) 1).contractibleSpace
      ⟨0, mem_ball_self one_pos⟩
    (hφ.isEmbedding.homeomorphImage (ball (0 : EuclideanSpace ℝ (Fin 3)) 1)).symm.contractibleSpace
  have hx : φ 0 ∈ φ '' ball 0 1 := ⟨0, mem_ball_self one_pos, rfl⟩
  obtain ⟨ξ₂, ξ₃, γ, hp₂, hp₃, h23, hγ, hc₂, hc₃⟩ :=
    TriangulationB.exists_spider_cwComplex (T := T) hx ξ₁ ⟨ζ, hζ.trans hc₁.symm⟩
  obtain ⟨s, γ', hcor, hs, hc⟩ := exists_corresponds_of_spider e hT hφ hx hu hfield ξ₂
    (fun c => (γ c).cast rfl (congrFun hp₂ c))
    (fun c => (congrFun hp₂ c).trans (hpt c)) (fun c t => hγ c t) hc₂
  refine ⟨u, hu, _, s, ξ₂, γ', hσ, hcor, hs, hc, ?_⟩
  rw [h23]
  exact himg ξ₃ hp₃ (by rw [hc₃, hc₁])

omit [CompactSpace M] in
/-- **The correspondence in the other part of the library**, on some triangulation of the copy.  On a copy
of the manifold a spider and the copy of a representative field correspond, and the spider
presents the image of the combinatorial Euler structure in the CW structure of the
triangulation. -/
theorem exists_corresponds (h : SmoothEulerStructure.IsCanonical (𝓡 3) T e' σ) [Nonempty N]
    (e : N ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ M) :
    letI := (T.copy e.toHomeomorph).cwComplex
    haveI := (T.copy e.toHomeomorph).finite_cwComplex
    ∃ (u : ∀ x : M, TangentSpace (𝓡 3) x) (hu : IsRelativeVectorField (𝓡 3) u) (x : N)
      (s : Canon.EulerSpider N x) (K : Canon.SmoothTriangulation 3 N)
      (ξ : @EulerChain M _ T.cwComplex T.finite_cwComplex)
      (γ : ∀ a : Σ n, Canon.Cell N n, Path x (Canon.cellCenter (X := N) a.1 a.2)),
      SmoothEulerStructure.mk u hu = σ ∧
      K.Corresponds s.eulerStructure (pullField e u hu) ∧
      (∀ a, Path.Homotopic.Quotient.mk (γ a) = s.arc a) ∧
      @EulerChain.chain M _ T.cwComplex T.finite_cwComplex ξ =
        @signedCellSum M _ T.cwComplex _ _ (fun c => simplexChain
          (((γ (T.copyCell e.toHomeomorph c)).map e.continuous).toContinuousMap.comp
            ⟨stdSimplexHomeomorphUnitInterval, stdSimplexHomeomorphUnitInterval.continuous⟩)) ∧
      @EulerStructure.IsSubdivisionImage M _ T.cwComplex cw T.finite_cwComplex fin e'
        (@EulerStructure.mk M _ T.cwComplex T.finite_cwComplex ξ) := by
  obtain ⟨u, hu, x, s, ξ, γ, h1⟩ := h.exists_corresponds_otherCopy e
  exact ⟨u, hu, x, s, _, ξ, γ, h1⟩

end SmoothEulerStructure.IsCanonical
