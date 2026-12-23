/-
Diffeomorphisms of a surface which extend over a filling.
-/
import Canon.DefectTQFT.Proofs.RT.MappingCylinder.WeightFactor
import Canon.DGGPR.Proofs.LawsHold.CylinderGluing
import Canon.Lemmas.Bordism.CollarUnique
import Canon.Lemmas.Bordism.Cut
import Canon.Lemmas.Manifold.ShrunkCollar

/-!
# Diffeomorphisms which extend over a cobordism

If a diffeomorphism of the outgoing end of a cobordism extends to a diffeomorphism onto another
cobordism which carries one graph onto the other, then the operator of the diffeomorphism carries
the map of the first cobordism to a non-zero multiple of the map of the second.  The multiple
depends on the bordisms and the weights only, so it is the same for all graphs.

## Main results

* `DefectTQFT.RT.map_comp_of_extends`: the multiple, as a power of `D / Δ₋`.
* `DefectTQFT.RT.exists_fillingVector_of_boundary`: the vectors of fillings, when only the boundary
  is respected; one non-zero multiple for all graphs.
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

/-- **A diffeomorphism which extends over a cobordism**: the exponent of the anomaly does not
depend on the graphs. -/
theorem map_comp_of_extends (hθ : TensorCat.IsModular k θ)
    (hD : D ^ 2 = TensorCat.premodularDim k θ) (Z : RTTheory k θ D) {R S T : DecoratedSurface C}
    {M : DecoratedCobordism R S} {N : DecoratedCobordism R T}
    {f : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ T.surface.carrier}
    (hf : S.surface.orientation.Preserves T.surface.orientation f)
    (hm : MarkedPoint.map f '' S.marks = T.marks) {A : DecoratedCobordism S T}
    (hA : A.IsMappingCylinder f)
    (ψ : M.toBordismB.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ N.toBordismB.carrier)
    (hψ : M.toBordismB.orientation.Preserves N.toBordismB.orientation ψ)
    (hin : ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × R.surface.carrier, p.1.1 0 < ε →
      ψ (M.toBordismB.inCollar p) = N.toBordismB.inCollar p)
    (hout : ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × S.surface.carrier, p.1.1 0 < ε →
      ψ (M.toBordismB.outCollar p) = N.toBordismB.outCollar (p.1, f p.2))
    (hfig : M.graph.figure.map ψ = N.graph.figure) :
    Z.map M ≫ Z.map A = (D / TensorCat.gaussSum k θ (-1)) ^
      (M.weight + A.weight - S.toExtendedSurface.intersectionForm.maslovIndexB
        (M.toBordismB.pushLagrangian R.lagrangian) S.lagrangian
        (A.toBordismB.pullLagrangian T.lagrangian) - N.weight) • Z.map N := by
  classical
  obtain ⟨X, hX⟩ := DecoratedCobordism.exists_isGluing M A
  rw [← Z.isGraphTQFT.1.map_comp M A X hX]
  obtain ⟨j₁, j₂, hg, hsupp, hfig₁, hfig₂, β, hβ, hw⟩ := hX
  rw [S.toExtendedSurface.isIntersectionForm_intersectionForm.eq hβ, ← hw,
    ← map_reweight hθ hD Z N X.weight]
  refine Z.isGraphTQFT.1.map_congr X _ ?_
  let g := pushIso f hf hm
  let L' := S.lagrangian.comap (singularCohomologyB.map ℝ ℝ 1 ⟨f, f.continuous⟩)
  have hL' : T.surface.IsLagrangianB L' := isLagrangianB_comap S T f hf
  let A₀ := reread S.lagrangian S.isLagrangian L' hL' A
  let X₀ := reweight (reread R.lagrangian R.isLagrangian L' hL' X)
    (M.weight + A₀.weight - β.maslovIndexB (M.toBordismB.pushLagrangian R.lagrangian) S.lagrangian
      (A₀.toBordismB.pullLagrangian L'))
  have hX₀ : M.IsGluing A₀ X₀ := ⟨j₁, j₂, hg, hsupp, hfig₁, hfig₂, β, hβ, rfl⟩
  have hA₀ : A₀.IsMappingCylinder g.toDiffeomorph := hA
  obtain ⟨χ, hχ, hχfig, -⟩ := hA₀.gluing_right hX₀
  obtain ⟨δ, hδ, hψout⟩ := hout
  have hψ' : CGP.IsBordismEquiv (M := R.surface) (N := T.surface) (M.relabelOut g).toBordismB
      N.toBordismB ψ := ⟨hψ, hin, δ, hδ, fun p hp => ?_⟩
  · refine ⟨χ.trans ψ, CGP.IsBordismEquiv.trans hχ hψ', ?_, rfl⟩
    show _ = N.graph.figure
    rw [← hfig]
    exact ((BordismFigure.map_map_eq χ ψ _ (χ.mdifferentiable (by simp))
      (ψ.mdifferentiable (by simp))).symm).trans (congrArg (BordismFigure.map ψ) hχfig)
  · refine (hψout (p.1, f.symm p.2) hp).trans ?_
    simp

/-- **A diffeomorphism which extends over a filling up to collars**: for all graphs away from the
boundary, its operator carries the vector of the filling to one non-zero multiple of the vector of
the image. -/
theorem exists_fillingVector_of_boundary (hθ : TensorCat.IsModular k θ)
    (hD : D ^ 2 = TensorCat.premodularDim k θ) (Z : RTTheory k θ D) {S T : DecoratedSurface C}
    {W' : BordismB (DecoratedSurface.empty : DecoratedSurface C).surface S.surface}
    {W : BordismB (DecoratedSurface.empty : DecoratedSurface C).surface T.surface}
    {f : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ T.surface.carrier}
    (hf : S.surface.orientation.Preserves T.surface.orientation f)
    (hm : MarkedPoint.map f '' S.marks = T.marks) {φ : Z.obj S ⟶ Z.obj T}
    (hφ : IsCylinderOperator Z.map f φ)
    (ψ : W'.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ W.carrier)
    (hψ : W'.orientation.Preserves W.orientation ψ)
    (hbd : ∀ y, ψ (W'.outEnd y) = W.outEnd (f y)) (n' n : ℤ) :
    ∃ c : k, c ≠ 0 ∧ ∀ (G' : CobordismGraph (S := DecoratedSurface.empty) W')
      (G : CobordismGraph (S := DecoratedSurface.empty) W) (K : Set W.carrier),
      IsClosed K → Disjoint K (Set.range W.outEnd) → (∀ z ∈ G.figure.1, z.1 ∈ K) →
      (∀ w ∈ G.figure.2, ∀ q, w.1 q ∈ K) →
      BordismFigure.map (C := C) (X := W'.carrier) (Y := W.carrier) ψ G'.figure = G.figure →
      φ.hom (fillingVector Z.map Z.unit ⟨W', G', n'⟩) =
        c • fillingVector Z.map Z.unit ⟨W, G, n⟩ := by
  obtain ⟨Cyl, hCyl, rfl⟩ := hφ
  obtain ⟨d⟩ := nonempty_surgeryData k hθ
  refine ⟨(D / TensorCat.gaussSum k θ (-1)) ^
    (n' + Cyl.weight - S.toExtendedSurface.intersectionForm.maslovIndexB
      (W'.pushLagrangian (DecoratedSurface.empty : DecoratedSurface C).lagrangian) S.lagrangian
      (Cyl.toBordismB.pullLagrangian T.lagrangian) - n),
    zpow_ne_zero _ (div_ne_zero (d.ne_zero hD) (right_ne_zero_of_mul (d.hd ▸ d.hd0))),
    fun G' G K hK hK₀ hK₁ hK₂ hfig => ?_⟩
  show ((Z.unit.hom ≫ Z.map ⟨W', G', n'⟩) ≫ Z.map Cyl).hom 1 = _
  rw [Category.assoc]
  have hc : Continuous W.outCollar := W.isLocalDiffeomorph_outCollar.contMDiff.continuous
  obtain ⟨δ, hδ, hδK⟩ := Manifold.exists_forall_halfLineCoord_lt_mem
    (hK.isOpen_compl.preimage hc) fun x => fun hx => Set.disjoint_left.1 hK₀ hx ⟨x, rfl⟩
  have hδ' : 0 < δ / 2 := half_pos hδ
  -- the part of the collar below the height is closed and away from the graph
  let A : Set W.carrier := W.outCollar '' ({p | Manifold.halfLineCoord p ≤ δ / 2} ×ˢ univ)
  have hA : IsClosed A :=
    (((Manifold.isCompact_halfLineCoord_le _).prod isCompact_univ).image hc).isClosed
  have hAK : ∀ w ∈ A, w ∉ K := by
    rintro _ ⟨p, ⟨hp, -⟩, rfl⟩
    exact hδK p (lt_of_le_of_lt hp (by linarith))
  let c₁ := fun p : EuclideanHalfSpace 1 × T.surface.carrier =>
    ψ (W'.outCollar (p.1, f.symm p.2))
  obtain ⟨Φ, ε, hε, hΦ, hΦfix, hΦor⟩ := Manifold.exists_diffeomorph_comp_collar_eq
    (I := 𝓡∂ (2 + 1)) (J := 𝓡 2) (c := c₁)
    (c' := Manifold.shrunkCollar W.outCollar (δ / 2))
    (fun p => IsLocalDiffeomorphAt.comp (𝓡∂ (2 + 1)) W.carrier
      (IsLocalDiffeomorphAt.comp (𝓡∂ (2 + 1)) _
        ((Diffeomorph.prodCongr (Diffeomorph.refl (𝓡∂ 1) (EuclideanHalfSpace 1) ∞) f.symm)
          |>.isLocalDiffeomorph p)
        (W'.isLocalDiffeomorph_outCollar _)) (ψ.isLocalDiffeomorph _))
    (ψ.injective.comp (W'.injective_outCollar.comp
      (Function.injective_id.prodMap f.symm.injective)))
    (Manifold.isLocalDiffeomorph_shrunkCollar W.isLocalDiffeomorph_outCollar hδ')
    (Manifold.injective_shrunkCollar W.injective_outCollar hδ')
    (fun x => by
      have h0 : (Manifold.halfLineMk 0).1 0 < δ / 2 / 4 := by
        show Manifold.halfLineCoord (Manifold.halfLineMk 0) < δ / 2 / 4
        rw [Manifold.halfLineCoord_mk_of_nonneg le_rfl]
        linarith
      refine ((hbd (f.symm x)).trans ?_)
      rw [f.apply_symm_apply]
      exact (Manifold.shrunkCollar_of_lt (p := (Manifold.halfLineMk 0, x)) hδ' h0).symm)
  have hout₂ : ∀ w ∉ A, Φ w = w := fun w hw => hΦfix w fun ⟨p, hp⟩ => hw
    ⟨(Manifold.halfLineMap (SmoothReparam.shrink (δ / 2)) p.1, p.2),
      ⟨le_of_lt (Manifold.halfLineCoord_halfLineMap_shrink_lt hδ' p.1), mem_univ _⟩, hp⟩
  have hor : W'.orientation.Preserves W.orientation (ψ.trans Φ) :=
    hψ.diffeomorph_trans (hΦor _ _ (Manifold.Orientation.Preserves.shrunkCollar
      W.isLocalDiffeomorph_outCollar
      (Manifold.Orientation.neg_preserves_iff.2 W.reverses_outCollar) hδ'))
  refine (congrArg (fun v => (Z.unit.hom ≫ v).hom (1 : k))
    (map_comp_of_extends hθ hD Z (M := ⟨W', G', n'⟩) (N := ⟨W, G, n⟩) hf hm hCyl (ψ.trans Φ) hor
      ⟨1, one_pos, fun p _ => (IsEmpty.false p.2).elim⟩
      ⟨min ε (δ / 2 / 4), lt_min hε (by linarith), fun p hp => ?_⟩ ?_)).trans
    (by dsimp only; rw [Linear.comp_smul]; rfl)
  · show Φ (ψ (W'.outCollar p)) = _
    rw [show ψ (W'.outCollar p) = c₁ (p.1, f p.2) by simp [c₁]]
    refine (hΦ (p.1, f p.2) (hp.trans_le (min_le_left _ _) :)).trans ?_
    exact Manifold.shrunkCollar_of_lt (p := (p.1, f p.2)) hδ' (hp.trans_le (min_le_right _ _))
  · refine ((BordismFigure.map_map_eq ψ Φ G'.figure (ψ.mdifferentiable (by simp))
      (Φ.mdifferentiable (by simp))).symm).trans ?_
    rw [hfig]
    show BordismFigure.map Φ G.figure = G.figure
    refine Prod.ext ((image_congr fun z hz => ?_).trans (image_id _))
      ((image_congr fun w hw => ?_).trans (image_id _))
    · have hev : (Φ : W.carrier → W.carrier) =ᶠ[nhds z.1] id :=
        Filter.eventuallyEq_of_mem (hA.isOpen_compl.mem_nhds fun h => hAK _ h (hK₁ z hz))
          fun w hw => hout₂ w hw
      obtain ⟨x, v, u, a⟩ := z
      have hx : Φ x = x := hev.eq_of_nhds
      simp only [hev.mfderiv_eq, mfderiv_id, id]
      exact Sigma.ext hx (by rfl)
    · exact Prod.ext (funext fun q => hout₂ _ fun h => hAK _ h (hK₂ w hw q)) rfl

end DefectTQFT.RT

end
