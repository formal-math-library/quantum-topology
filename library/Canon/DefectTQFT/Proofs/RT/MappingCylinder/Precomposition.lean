/-
Diffeomorphisms of a surface which extend over a cobordism leaving it.
-/
import Canon.DefectTQFT.Proofs.RT.MappingCylinder.Extension
import Canon.Lemmas.CGP.DiffeomorphicEquivalence

/-!
# Diffeomorphisms of the incoming end which extend over a cobordism

If a diffeomorphism of the incoming end of a cobordism extends to a diffeomorphism onto another
cobordism which carries one graph onto the other, then the operator of the diffeomorphism followed
by the map of the second cobordism is a multiple of the map of the first.  The multiple depends on
the bordisms and the weights only, so it is the same for all graphs.

## Main results

* `DefectTQFT.RT.map_comp_map_of_extends`: the multiple, as a power of `D / Δ₋`.
* `DefectTQFT.RT.exists_comp_map_of_boundary`: when only the boundary is respected, one non-zero
  multiple for all graphs of a cofilling.
-/

open scoped Manifold ContDiff
open AlgebraicTopology BordismB CategoryTheory MonoidalCategory DGGPR Set

noncomputable section

universe v

namespace DefectTQFT.RT

open MappingCylinder

variable {k : Type v} [Field k] [IsAlgClosed k] {C : Type (v + 1)} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [BraidedCategory C] [RigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {D : k}

/-- **A diffeomorphism which extends over a cobordism leaving the surface**: the exponent of the
anomaly does not depend on the graphs. -/
theorem map_comp_map_of_extends (hθ : TensorCat.IsModular k θ)
    (hD : D ^ 2 = TensorCat.premodularDim k θ) (Z : RTTheory k θ D) {S T R : DecoratedSurface C}
    {M : DecoratedCobordism S R} {N : DecoratedCobordism T R}
    {f : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ T.surface.carrier}
    (hf : S.surface.orientation.Preserves T.surface.orientation f)
    (hm : MarkedPoint.map f '' S.marks = T.marks) {A : DecoratedCobordism S T}
    (hA : A.IsMappingCylinder f)
    (ψ : M.toBordismB.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ N.toBordismB.carrier)
    (hψ : M.toBordismB.orientation.Preserves N.toBordismB.orientation ψ)
    (hin : ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × S.surface.carrier, p.1.1 0 < ε →
      ψ (M.toBordismB.inCollar p) = N.toBordismB.inCollar (p.1, f p.2))
    (hout : ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × R.surface.carrier, p.1.1 0 < ε →
      ψ (M.toBordismB.outCollar p) = N.toBordismB.outCollar p)
    (hfig : M.graph.figure.map ψ = N.graph.figure) :
    Z.map A ≫ Z.map N = (D / TensorCat.gaussSum k θ (-1)) ^
      (A.weight + N.weight - T.toExtendedSurface.intersectionForm.maslovIndexB
        (A.toBordismB.pushLagrangian S.lagrangian) T.lagrangian
        (N.toBordismB.pullLagrangian R.lagrangian) - M.weight) • Z.map M := by
  classical
  obtain ⟨X, hX⟩ := DecoratedCobordism.exists_isGluing A N
  rw [← Z.isGraphTQFT.1.map_comp A N X hX]
  obtain ⟨j₁, j₂, hg, hsupp, hfig₁, hfig₂, β, hβ, hw⟩ := hX
  rw [T.toExtendedSurface.isIntersectionForm_intersectionForm.eq hβ, ← hw,
    ← map_reweight hθ hD Z M X.weight]
  refine Z.isGraphTQFT.1.map_congr X _ ?_
  let g := pushIso f hf hm
  let L' := S.lagrangian.comap (singularCohomologyB.map ℝ ℝ 1 ⟨f, f.continuous⟩)
  have hL' : T.surface.IsLagrangianB L' := isLagrangianB_comap S T f hf
  let A₀ := reread S.lagrangian S.isLagrangian L' hL' A
  let N₀ := reread L' hL' R.lagrangian R.isLagrangian N
  let X₀ := reweight (reread S.lagrangian S.isLagrangian R.lagrangian R.isLagrangian X)
    (A₀.weight + N.weight - β.maslovIndexB (A₀.toBordismB.pushLagrangian S.lagrangian) L'
      (N₀.toBordismB.pullLagrangian R.lagrangian))
  have hX₀ : A₀.IsGluing N₀ X₀ := ⟨j₁, j₂, hg, hsupp, hfig₁, hfig₂, β, hβ, rfl⟩
  have hA₀ : A₀.IsMappingCylinder g.toDiffeomorph := hA
  obtain ⟨χ, hχ, hχfig, -⟩ := hA₀.gluing_left hX₀
  have hψ' : CGP.IsBordismEquiv (M := S.surface) (N := R.surface) M.toBordismB
      (N₀.relabelIn g).toBordismB ψ := ⟨hψ, hin, hout⟩
  refine ⟨χ.trans ψ.symm, CGP.IsBordismEquiv.trans hχ hψ'.symm, ?_, rfl⟩
  show _ = M.graph.figure
  have h := congrArg (BordismFigure.map ψ.symm) hfig
  rw [BordismFigure.map_map_eq ψ ψ.symm _ (ψ.mdifferentiable (by simp))
    (ψ.symm.mdifferentiable (by simp))] at h
  refine ((BordismFigure.map_map_eq χ ψ.symm _ (χ.mdifferentiable (by simp))
    (ψ.symm.mdifferentiable (by simp))).symm).trans
      ((congrArg (BordismFigure.map ψ.symm) hχfig).trans (h.symm.trans ?_))
  rw [show (ψ.symm ∘ ψ : M.toBordismB.carrier → M.toBordismB.carrier) = id from
    funext ψ.symm_apply_apply]
  refine Prod.ext ?_ (image_id _)
  change (fun z => _) '' M.graph.figure.1 = M.graph.figure.1
  convert image_id M.graph.figure.1 using 2
  simp only [mfderiv_id]
  rfl

/-- **A diffeomorphism which extends over a cofilling up to collars**: for all graphs away from
the boundary, the operator followed by the map of the cofilling is one non-zero multiple of the
map of the cofilling which carries the graph pulled back. -/
theorem exists_comp_map_of_boundary (hθ : TensorCat.IsModular k θ)
    (hD : D ^ 2 = TensorCat.premodularDim k θ) (Z : RTTheory k θ D) {S T : DecoratedSurface C}
    {W : BordismB T.surface (DecoratedSurface.empty : DecoratedSurface C).surface}
    {W' : BordismB S.surface (DecoratedSurface.empty : DecoratedSurface C).surface}
    {f : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ T.surface.carrier}
    (hf : S.surface.orientation.Preserves T.surface.orientation f)
    (hm : MarkedPoint.map f '' S.marks = T.marks) {A : Z.obj S ⟶ Z.obj T}
    (hA : IsCylinderOperator Z.map f A)
    (ψ : W'.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ W.carrier)
    (hψ : W'.orientation.Preserves W.orientation ψ)
    (hbd : ∀ x, ψ (W'.inEnd x) = W.inEnd (f x)) (n n' : ℤ) :
    ∃ c : k, c ≠ 0 ∧ ∀ (G : CobordismGraph (S' := DecoratedSurface.empty) W)
      (G' : CobordismGraph (S' := DecoratedSurface.empty) W') (K : Set W.carrier),
      IsClosed K → Disjoint K (Set.range W.inEnd) → (∀ z ∈ G.figure.1, z.1 ∈ K) →
      (∀ w ∈ G.figure.2, ∀ q, w.1 q ∈ K) →
      BordismFigure.map (C := C) (X := W'.carrier) (Y := W.carrier) ψ G'.figure = G.figure →
      A ≫ Z.map ⟨W, G, n⟩ = c • Z.map ⟨W', G', n'⟩ := by
  obtain ⟨A, hA, rfl⟩ := hA
  obtain ⟨d⟩ := nonempty_surgeryData k hθ
  refine ⟨(D / TensorCat.gaussSum k θ (-1)) ^
    (A.weight + n - T.toExtendedSurface.intersectionForm.maslovIndexB
      (A.toBordismB.pushLagrangian S.lagrangian) T.lagrangian
      (W.pullLagrangian (DecoratedSurface.empty : DecoratedSurface C).lagrangian) - n'),
    zpow_ne_zero _ (div_ne_zero (d.ne_zero hD) (right_ne_zero_of_mul (d.hd ▸ d.hd0))),
    fun G G' K hK hK₀ hK₁ hK₂ hfig => ?_⟩
  have hc : Continuous W.inCollar := W.isLocalDiffeomorph_inCollar.contMDiff.continuous
  obtain ⟨δ, hδ, hδK⟩ := Manifold.exists_forall_halfLineCoord_lt_mem
    (hK.isOpen_compl.preimage hc) fun x => fun hx => Set.disjoint_left.1 hK₀ hx ⟨x, rfl⟩
  have hδ' : 0 < δ / 2 := half_pos hδ
  -- the part of the collar below the height is closed and away from the graph
  let B : Set W.carrier := W.inCollar '' ({p | Manifold.halfLineCoord p ≤ δ / 2} ×ˢ univ)
  have hB : IsClosed B :=
    (((Manifold.isCompact_halfLineCoord_le _).prod isCompact_univ).image hc).isClosed
  have hBK : ∀ w ∈ B, w ∉ K := by
    rintro _ ⟨p, ⟨hp, -⟩, rfl⟩
    exact hδK p (lt_of_le_of_lt hp (by linarith))
  let c₁ := fun p : EuclideanHalfSpace 1 × T.surface.carrier =>
    ψ (W'.inCollar (p.1, f.symm p.2))
  obtain ⟨Φ, ε, hε, hΦ, hΦfix, hΦor⟩ := Manifold.exists_diffeomorph_comp_collar_eq
    (I := 𝓡∂ (2 + 1)) (J := 𝓡 2) (c := c₁)
    (c' := Manifold.shrunkCollar W.inCollar (δ / 2))
    (fun p => IsLocalDiffeomorphAt.comp (𝓡∂ (2 + 1)) W.carrier
      (IsLocalDiffeomorphAt.comp (𝓡∂ (2 + 1)) _
        ((Diffeomorph.prodCongr (Diffeomorph.refl (𝓡∂ 1) (EuclideanHalfSpace 1) ∞) f.symm)
          |>.isLocalDiffeomorph p)
        (W'.isLocalDiffeomorph_inCollar _)) (ψ.isLocalDiffeomorph _))
    (ψ.injective.comp (W'.injective_inCollar.comp
      (Function.injective_id.prodMap f.symm.injective)))
    (Manifold.isLocalDiffeomorph_shrunkCollar W.isLocalDiffeomorph_inCollar hδ')
    (Manifold.injective_shrunkCollar W.injective_inCollar hδ')
    (fun x => by
      have h0 : (Manifold.halfLineMk 0).1 0 < δ / 2 / 4 := by
        show Manifold.halfLineCoord (Manifold.halfLineMk 0) < δ / 2 / 4
        rw [Manifold.halfLineCoord_mk_of_nonneg le_rfl]
        linarith
      refine ((hbd (f.symm x)).trans ?_)
      rw [f.apply_symm_apply]
      exact (Manifold.shrunkCollar_of_lt (p := (Manifold.halfLineMk 0, x)) hδ' h0).symm)
  have hout₂ : ∀ w ∉ B, Φ w = w := fun w hw => hΦfix w fun ⟨p, hp⟩ => hw
    ⟨(Manifold.halfLineMap (SmoothReparam.shrink (δ / 2)) p.1, p.2),
      ⟨le_of_lt (Manifold.halfLineCoord_halfLineMap_shrink_lt hδ' p.1), mem_univ _⟩, hp⟩
  have hor : W'.orientation.Preserves W.orientation (ψ.trans Φ) :=
    hψ.diffeomorph_trans (hΦor _ _ (Manifold.Orientation.Preserves.shrunkCollar
      W.isLocalDiffeomorph_inCollar W.preserves_inCollar hδ'))
  refine map_comp_map_of_extends hθ hD Z (M := ⟨W', G', n'⟩) (N := ⟨W, G, n⟩) hf hm hA
    (ψ.trans Φ) hor ⟨min ε (δ / 2 / 4), lt_min hε (by linarith), fun p hp => ?_⟩
    ⟨1, one_pos, fun p _ => (IsEmpty.false p.2).elim⟩ ?_
  · show Φ (ψ (W'.inCollar p)) = _
    rw [show ψ (W'.inCollar p) = c₁ (p.1, f p.2) by simp [c₁]]
    refine (hΦ (p.1, f p.2) (hp.trans_le (min_le_left _ _) :)).trans ?_
    exact Manifold.shrunkCollar_of_lt (p := (p.1, f p.2)) hδ' (hp.trans_le (min_le_right _ _))
  · refine ((BordismFigure.map_map_eq ψ Φ G'.figure (ψ.mdifferentiable (by simp))
      (Φ.mdifferentiable (by simp))).symm).trans ?_
    rw [hfig]
    show BordismFigure.map Φ G.figure = G.figure
    refine Prod.ext ((image_congr fun z hz => ?_).trans (image_id _))
      ((image_congr fun w hw => ?_).trans (image_id _))
    · have hev : (Φ : W.carrier → W.carrier) =ᶠ[nhds z.1] id :=
        Filter.eventuallyEq_of_mem (hB.isOpen_compl.mem_nhds fun h => hBK _ h (hK₁ z hz))
          fun w hw => hout₂ w hw
      obtain ⟨x, v, u, a⟩ := z
      have hx : Φ x = x := hev.eq_of_nhds
      simp only [hev.mfderiv_eq, mfderiv_id, id]
      exact Sigma.ext hx (by rfl)
    · exact Prod.ext (funext fun q => hout₂ _ fun h => hBK _ h (hK₂ w hw q)) rfl

end DefectTQFT.RT

end
