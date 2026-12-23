/-
Closed 4-manifolds glued from two fillings of a 3-manifold.
-/
import Canon.Lemmas.Bordism.BoundarylessEnds
import Canon.Lemmas.Bordism.FundamentalCycleGluing
import Canon.Lemmas.Bordism.OrientedBoundaryCollar
import Canon.Lemmas.ComparisonTheorems.QuadraticLinking.Products
import Canon.Lemmas.NegativeDefiniteFilling.Domain.DeformedChern
import Canon.Lemmas.NegativeDefiniteFilling.Domain.Excision

/-!
# Two fillings of a 3-manifold make a closed 4-manifold

Let `M` be a closed oriented 3-manifold, `W` a compact oriented 4-manifold with boundary
`M` and `V` one with boundary `M` reversed.  Along `M` they make a closed oriented 4-manifold `X`.
Complex spin structures of `W` and `V` with one restriction to `M` are those of pairs which glue to
a pair of `X`, whose first Chern class restricts to theirs, up to torsion.  Complex classes of
`(W, M)` and `(V, M)` which lift the coboundaries of one class of `H¹(M; ℂ/ℤ)` are together the
image of an integral class of `X`.  So the products on `W` and on `V` add up to products of integral
classes of `X`.

## Main definitions

* `ComparisonTheorems.QuadraticLinking.capOfCollar`: a manifold with reversed boundary as a bordism.

## Main results

* `ComparisonTheorems.QuadraticLinking.exists_closed_products_of_isPositiveFrame`: the closed 4-manifold
  and its products, given a frame of `M`.
-/

open scoped Manifold ContDiff
open Set Function Manifold AlgebraicTopology FloerAnalysis FurtherNotions

noncomputable section

namespace ComparisonTheorems.QuadraticLinking

section Cap

variable {m : ℕ} {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin m)) Y] [IsManifold (𝓡 m) ∞ Y]
  {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]
  [ChartedSpace (EuclideanHalfSpace (m + 1)) X] [IsManifold (𝓡∂ (m + 1)) ∞ X]
  {oY : Manifold.Orientation (𝓡 m) Y} {o : Manifold.Orientation (𝓡∂ (m + 1)) X} {j : Y → X}

/-- A compact manifold with a collar of its boundary which reverses the opposite of an orientation
of the boundary, as a bordism from the boundary with that orientation to the empty manifold. -/
@[reducible] def capOfCollar {c : EuclideanHalfSpace 1 × Y → X}
    (hc : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 m)) (𝓡∂ (m + 1)) ∞ c) (hci : Injective c)
    (hc0 : ∀ x, c (halfLineMk 0, x) = j x) (hjb : range j = (𝓡∂ (m + 1)).boundary X)
    (hrev : (BordismB.halfLine.prod (-oY)).Reverses o c) :
    BordismB { carrier := Y, orientation := oY } (BordismB.ClosedOrientedManifold.empty m) :=
  { carrier := X
    orientation := o
    inCollar := c
    outCollar := fun p => isEmptyElim p.2
    isLocalDiffeomorph_inCollar := hc
    injective_inCollar := hci
    preserves_inCollar := by
      rw [Orientation.prod_neg] at hrev
      exact Orientation.neg_reverses_iff.1 hrev
    isLocalDiffeomorph_outCollar := fun p => isEmptyElim p.2
    injective_outCollar := fun p => isEmptyElim p.2
    reverses_outCollar := fun p => isEmptyElim p.2
    disjoint_range := Set.disjoint_right.2 fun z hz => by
      obtain ⟨p, -⟩ := hz
      exact isEmptyElim p.2
    boundary_eq :=
      (bordismOfCollar hc hci hc0 hjb hrev).boundary_eq.trans (Set.union_comm _ _) }

end Cap

/-- Excision of the second piece of a gluing, for all coefficients. -/
theorem bijective_map_glueInl {m : ℕ} {A B C : BordismB.ClosedOrientedManifold m}
    (W₁ : BordismB A B) (W₂ : BordismB B C) (R K : Type) [CommRing R] [AddCommGroup K] [Module R K]
    (n : ℕ) (h : MapsTo (⟨BordismB.glueInl W₁ W₂, BordismB.continuous_glueInl W₁ W₂⟩ :
      C(W₁.carrier, BordismB.GlueCarrier W₁ W₂)) (range W₁.outEnd)
        (range (BordismB.glueInr W₁ W₂))) :
    Bijective (relativeCohomology.map R K n _ h) := by
  have hc : ∀ {N W : Type} [TopologicalSpace N] [TopologicalSpace W]
      {c : EuclideanHalfSpace 1 × N → W}, Topology.IsOpenEmbedding c →
        Topology.IsOpenEmbedding (c ∘ halfLineHomeomorph.prodCongr (Homeomorph.refl N)) :=
    fun h => h.comp (Homeomorph.isOpenEmbedding _)
  exact GluedSpace.bijective_relativeCohomology_inl (a := W₁.outEnd) (b := W₂.inEnd)
    (c₁ := ⟨_, (hc W₁.isOpenEmbedding_outCollar).continuous⟩)
    (c₂ := ⟨_, (hc W₂.isOpenEmbedding_inCollar).continuous⟩)
    W₁.isClosedEmbedding_outCollar_zero W₂.isClosedEmbedding_inCollar_zero
    (hc W₁.isOpenEmbedding_outCollar) (hc W₂.isOpenEmbedding_inCollar)
    (fun _ => rfl) (fun _ => rfl) n h

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M] [Nonempty M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M}
  {W : Type} [TopologicalSpace W] [T2Space W] [CompactSpace W]
  [ChartedSpace (EuclideanHalfSpace 4) W] [IsManifold (𝓡∂ 4) ∞ W]
  {oW : Manifold.Orientation (𝓡∂ 4) W} {j : C(M, W)}
  {V : Type} [TopologicalSpace V] [T2Space V] [CompactSpace V]
  [ChartedSpace (EuclideanHalfSpace 4) V] [IsManifold (𝓡∂ 4) ∞ V]
  {oV : Manifold.Orientation (𝓡∂ 4) V} {k : C(M, V)}

/-- The value of a product with a relative class does not depend on the fundamental cycle. -/
theorem _root_.Manifold.IsFundamentalCycle.linearCombination_cochainCup_eq {Z : Type}
    [TopologicalSpace Z] [T2Space Z] [CompactSpace Z] [ChartedSpace (EuclideanHalfSpace 4) Z]
    [IsManifold (𝓡∂ 4) ∞ Z] {oZ : Manifold.Orientation (𝓡∂ 4) Z} {z z' : singularChain Z (2 + 2)}
    (hz : IsFundamentalCycle oZ z) (hz' : IsFundamentalCycle oZ z')
    (x : relativeCocycles ℂ Z ℂ ((𝓡∂ 4).boundary Z) 2) {ψ : singularCochain Z ℂ 2}
    (hψ : ψ ∈ singularCocyclesB ℂ Z ℂ 2) :
    Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℂ ℂ) 2 2 x.1 ψ) z =
      Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℂ ℂ) 2 2 x.1 ψ) z' :=
  hz.linearCombination_eq_of_boundary hz' (R := ℂ)
    ⟨_, cochainCup_mem_relativeCochains_left (LinearMap.mul ℂ ℂ) 2 x.2.1 ψ,
      cochainCup_mem_singularCocycles _ x.2.2 hψ⟩

/-- An integral class which pulls back rationally to another one does so over `ℂ`, on cocycles. -/
theorem sub_mem_singularCoboundaries_of_map_eq {X Y : Type} [TopologicalSpace X]
    [TopologicalSpace Y] (f : C(Y, X)) (c : relativeCocycles ℤ X ℤ (∅ : Set X) 2)
    (d : relativeCocycles ℤ Y ℤ (∅ : Set Y) 2)
    (h : ∀ c' d', IsRationalImage (Submodule.Quotient.mk c) c' →
      IsRationalImage (Submodule.Quotient.mk d) d' →
        relativeCohomology.map ℚ ℚ 2 f (mapsTo_empty _ _) c' = d') :
    ((fun s => ((singularCochainMap ℤ ℤ 2 f c.1 s : ℤ) : ℂ)) - fun s => ((d.1 s : ℤ) : ℂ)) ∈
      singularCoboundariesB ℂ Y ℂ 2 := by
  have hrat : ∀ {Z : Type} [TopologicalSpace Z] (φ : relativeCocycles ℤ Z ℤ (∅ : Set Z) 2),
      ∃ ψ : relativeCocycles ℚ Z ℚ (∅ : Set Z) 2, ∀ s, ψ.1 s = φ.1 s := fun φ => by
    refine ⟨⟨Int.castAddHom ℚ ∘ φ.1, mem_relativeCochains_iff_forall.2
      fun _ h => (h (stdSimplex.vertex 0)).elim, mem_singularCocycles_iff.2 ?_⟩, fun _ => rfl⟩
    rw [singularCoboundary_comp_addMonoidHom_ringChange ℤ ℚ, mem_singularCocycles_iff.1 φ.2.2]
    exact funext fun _ => Int.cast_zero
  obtain ⟨c', hc'⟩ := hrat c
  obtain ⟨d', hd'⟩ := hrat d
  obtain ⟨η, -, hη⟩ := mem_relativeCoboundaries_succ_iff.1 ((relativeCohomology.mk_eq_mk_iff _ _).1
    (h _ _ ⟨c, c', hc', rfl, rfl⟩ ⟨d, d', hd', rfl, rfl⟩))
  refine ⟨(Rat.castHom ℂ).toAddMonoidHom ∘ η, ?_⟩
  rw [singularCoboundary_comp_addMonoidHom_ringChange ℚ ℂ, hη]
  funext s
  have hs : ((relativeCocycleMap ℚ ℚ 2 f (mapsTo_empty _ _) c').1 s : ℚ) =
      singularCochainMap ℤ ℤ 2 f c.1 s := hc' _
  show (((relativeCocycleMap ℚ ℚ 2 f (mapsTo_empty _ _) c').1 s - d'.1 s : ℚ) : ℂ) = _
  rw [hs, hd']
  simp

/-- **Two fillings make a closed 4-manifold.**  Let the 3-manifold `(M, o)` bound `W` and `(M, -o)`
bound `V`, with complex spin structures which have one restriction to `M`, and let `x₁` and `x₂`
lift the coboundary of one class of `H¹(M; ℂ/ℤ)`.  Then the sum of the numbers `x · x - x · c` of
the two fillings is the number `n · n - n · c` of an integral class `n` of a closed 4-manifold with
a complex spin structure of Chern class `c`.  A positive frame of `M` is given. -/
theorem exists_closed_products_of_isPositiveFrame
    {e : ∀ y : M, EuclideanSpace ℝ (Fin 3) →L[ℝ] TangentSpace (𝓡 3) y} (he : IsPositiveFrame o e)
    (hj : o.IsBoundary j oW) (hk : (-o).IsBoundary k oV)
    {S : AlmostComplexPair oW} {T : AlmostComplexPair oV} {t : VectorFieldClass (𝓡 3) M}
    (hS : RestrictsTo o j S.spinC t) (hT : RestrictsTo o k T.spinC t)
    {c₁ : relativeCocycles ℤ W ℤ (∅ : Set W) 2} {c₂ : relativeCocycles ℤ V ℤ (∅ : Set V) 2}
    (hc₁ : S.IsChernClass (Submodule.Quotient.mk c₁))
    (hc₂ : T.IsChernClass (Submodule.Quotient.mk c₂))
    {u : singularCohomologyB ℤ M (ℂ ⧸ AddSubgroup.zmultiples (1 : ℂ)) 1}
    {x₁ : relativeCocycles ℂ W ℂ ((𝓡∂ 4).boundary W) 2}
    {x₂ : relativeCocycles ℂ V ℂ ((𝓡∂ 4).boundary V) 2}
    (h₁ : IsConnectingLift j u x₁) (h₂ : IsConnectingLift k u x₂)
    {z₁ : singularChain W (2 + 2)} {z₂ : singularChain V (2 + 2)} (hz₁ : IsFundamentalCycle oW z₁)
    (hz₂ : IsFundamentalCycle oV z₂) :
    ∃ (X : BordismB (BordismB.ClosedOrientedManifold.empty 3)
        (BordismB.ClosedOrientedManifold.empty 3)) (R : AlmostComplexPair X.orientation)
      (c n : relativeCocycles ℤ X.carrier ℤ (∅ : Set X.carrier) 2)
      (z : singularChain X.carrier (2 + 2)), R.IsChernClass (Submodule.Quotient.mk c) ∧
        IsFundamentalCycle X.orientation z ∧
        ((Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℤ ℤ) 2 2 n.1 n.1) z -
            Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℤ ℤ) 2 2 n.1 c.1) z : ℤ) : ℂ) =
          (Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℂ ℂ) 2 2 x₁.1 x₁.1) z₁ -
            Finsupp.linearCombination ℤ
              (cochainCup (LinearMap.mul ℂ ℂ) 2 2 x₁.1 fun s => ((c₁.1 s : ℤ) : ℂ)) z₁) +
          (Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℂ ℂ) 2 2 x₂.1 x₂.1) z₂ -
            Finsupp.linearCombination ℤ
              (cochainCup (LinearMap.mul ℂ ℂ) 2 2 x₂.1 fun s => ((c₂.1 s : ℤ) : ℂ)) z₂) := by
  obtain ⟨γ, hγ, hγi, hγ0, hrev⟩ := hj.exists_collar_reverses hS.1.1
  obtain ⟨δ, hδ, hδi, hδ0, hδrev⟩ := hk.exists_collar_reverses hT.1.1
  let K : BordismB.ClosedOrientedManifold 3 := { carrier := M, orientation := o }
  let W₁ : BordismB (BordismB.ClosedOrientedManifold.empty 3) K :=
    bordismOfCollar hγ hγi hγ0 hj.2.2.1 hrev
  let W₂ : BordismB K (BordismB.ClosedOrientedManifold.empty 3) :=
    capOfCollar hδ hδi hδ0 hk.2.2.1 hδrev
  let X := BordismB.glue W₁ W₂
  have h : BordismB.IsGluing W₁ W₂ X _ _ := BordismB.isGluing_glue W₁ W₂
  let a : C(W, X.carrier) := ⟨BordismB.glueInl W₁ W₂, h.continuous_left⟩
  let b : C(V, X.carrier) := ⟨BordismB.glueInr W₁ W₂, h.continuous_right⟩
  -- the pair of the closed manifold
  have : Nonempty K.carrier := inferInstanceAs (Nonempty M)
  have h0 : (halfLineMk 0).1 0 = 0 := (BordismB.halfLine_coord_eq_zero_iff _).2 rfl
  have hjc : W₁.outEnd = j := ContinuousMap.ext hγ0
  have hkd : W₂.inEnd = k := ContinuousMap.ext hδ0
  have hS' := ((isEndFrame_outEnd W₁ (halfLineMk 0) he).restrictsTo_iff
    (isBoundaryPiece_outEnd W₁ h0) S t).1 (show RestrictsTo o W₁.outEnd S.spinC t by rwa [hjc])
  have hT' := ((isEndFrame_inEnd W₂ (halfLineMk 0) he).restrictsTo_iff
    (isBoundaryPiece_inEnd W₂ h0) T t).1 (show RestrictsTo o W₂.inEnd T.spinC t by rwa [hkd])
  obtain ⟨R, hR₁, hR₂, -, -⟩ := exists_gluedPair h he S T (Quotient.exact (hS'.symm.trans hT'))
  obtain ⟨r, hr⟩ := R.existsUnique_isChernClass.exists
  obtain ⟨c, rfl⟩ := Submodule.Quotient.mk_surjective _ r
  -- a fundamental cycle made of fundamental cycles of the fillings
  obtain ⟨y, hy⟩ := K.exists_isFundamentalCycle
  obtain ⟨y₀, hy₀⟩ := (BordismB.ClosedOrientedManifold.empty 3).exists_isFundamentalCycle
  obtain ⟨w₁, hw₁, hb₁⟩ := W₁.exists_isFundamentalCycle_boundary_eq hy₀ hy
  obtain ⟨w₂, hw₂, hb₂⟩ := W₂.exists_isFundamentalCycle_boundary_eq hy hy₀
  have hz := (h.isFundamentalCycle hw₁ hw₂ hb₁ hb₂).1
  have hz0 : singularChainBoundary X.carrier (2 + 2)
      (singularChainPush (2 + 2) a w₁ + singularChainPush (2 + 2) b w₂) = 0 := by
    have h1 := hz.2.1
    rw [ModelWithCorners.Boundaryless.boundary_eq_empty, mem_singularChainsIn_iff] at h1
    exact Finsupp.support_eq_empty.1 (Finset.eq_empty_of_forall_notMem fun σ hσ =>
      h1 σ hσ (stdSimplex.vertex 0))
  -- the integral class
  have hjr : range j = (𝓡∂ 4).boundary W := hj.2.2.1
  have hkr : range k = (𝓡∂ 4).boundary V := hk.2.2.1
  have hm₁ : ∀ S, S = range W₁.outEnd → MapsTo a S (range b) := by
    rintro _ rfl _ ⟨y, rfl⟩
    exact ⟨_, (DFunLike.congr_fun h.comp_outEnd_eq_comp_inEnd y).symm⟩
  have hm₂ : ∀ S, S = range W₂.inEnd → MapsTo b S (range a) := by
    rintro _ rfl _ ⟨y, rfl⟩
    exact ⟨_, DFunLike.congr_fun h.comp_outEnd_eq_comp_inEnd y⟩
  have E₁ : ∀ (R K : Type) [CommRing R] [AddCommGroup K] [Module R K] S (hS : S = range W₁.outEnd),
      Bijective (relativeCohomology.map R K 2 a (hm₁ S hS)) := by
    rintro R K _ _ _ _ rfl
    exact bijective_map_glueInl W₁ W₂ R K 2 _
  have E₂ : ∀ S (hS : S = range W₂.inEnd),
      Bijective (relativeCohomology.map ℂ ℂ 2 b (hm₂ S hS)) := by
    rintro _ rfl
    exact h.bijective_relativeCohomology_right ℂ 2 _
  have e₁ : (𝓡∂ 4).boundary W = range W₁.outEnd := by rw [hjc, hjr]
  have e₂ : (𝓡∂ 4).boundary V = range W₂.inEnd := by rw [hkd, hkr]
  obtain ⟨n, hnn, hnc⟩ := exists_integral_products hjr hkr hk.2.1
    (h.continuous_left.isClosedEmbedding h.injective_left).isEmbedding
    (h.continuous_right.isClosedEmbedding h.injective_right).isEmbedding
    (fun y => (h.eq_iff _ _).2 ⟨y, (hγ0 y).symm, (hδ0 y).symm⟩)
    (fun w v hwv => by
      obtain ⟨y, -, hy⟩ := (h.eq_iff w v).1 hwv
      exact ⟨y, (hδ0 y).symm.trans hy.symm⟩)
    (hm₁ _ e₁) (hm₂ _ e₂) (E₁ ℂ ℂ _ e₁).2 (E₂ _ e₂).2 (E₁ ℤ _ _ e₁).1 h₁ h₂ hw₁.2.1 hw₂.2.1 hz0
  have hc := hnc ⟨c.1, c.2.2⟩ c₁.1 c₂.1
    (sub_mem_singularCoboundaries_of_map_eq a c c₁ fun c' d' hc' hd' =>
      hR₁.map_isRationalImage_eq h.contMDiff_left h.preserves_left
        (W₁.boundary_eq ▸ subset_union_right) hc₁ hr hd' hc')
    (sub_mem_singularCoboundaries_of_map_eq b c c₂ fun c' d' hc' hd' =>
      hR₂.map_isRationalImage_eq h.contMDiff_right h.preserves_right
        (W₂.boundary_eq ▸ subset_union_left) hc₂ hr hd' hc')
  refine ⟨X, R, c, ⟨n.1, mem_relativeCochains_iff_forall.2
    fun _ h => (h (stdSimplex.vertex 0)).elim, n.2⟩, _, hr, hz, ?_⟩
  rw [Int.cast_sub, hnn, hc, hw₁.linearCombination_cochainCup_eq hz₁ x₁ x₁.2.2,
    hw₁.linearCombination_cochainCup_eq hz₁ x₁ (intCast_mem_singularCocycles c₁.2.2),
    hw₂.linearCombination_cochainCup_eq hz₂ x₂ x₂.2.2,
    hw₂.linearCombination_cochainCup_eq hz₂ x₂ (intCast_mem_singularCocycles c₂.2.2)]
  ring

end ComparisonTheorems.QuadraticLinking

end
