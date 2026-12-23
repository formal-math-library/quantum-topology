/-
One manifold spans in every theory of a modular category, in any universe.
-/
import Canon.DefectTQFT.HQFT.Surgery.Proofs.Spanning.LocalTheory
import Canon.DefectTQFT.Proofs.RT.AnyUniverse.Theory
import Canon.DefectTQFT.Proofs.RT.MappingCylinder.WeightShift
import Canon.Lemmas.ShortProofs.SurgeryHQFT.Spanning.Proofs.CarriedGraph

/-!
# One manifold spans in any universe

A modular category has a small model with spare copies.  The vectors of the fillings of a surface
have the same relations in a theory of the category and in one of the model, when the colours of
the marks are lifted to distinct ones.  So the graphs in one connected manifold span the space of
its connected boundary, as they do in the model.

## Main results

* `FurtherProofs.Orbifold.isRep_fillingVector`: the spaces of a theory are those of the
  universal construction of its numbers.
* `FurtherProofs.Orbifold.span_graphVectors_eq_top`: the graphs in one manifold at one weight
  span.
-/

open CategoryTheory MonoidalCategory DGGPR RibbonGraphB Set
open DefectTQFT DefectTQFT.RT DefectTQFT.RT.Recolour SkeinStructure.GraphBasis
open scoped Manifold ContDiff

noncomputable section

universe v u

namespace FurtherProofs.Orbifold

variable {k : Type v} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C] {θ' : 𝟭 C ≅ 𝟭 C} {D : k}

/-- **The spaces of a theory are those of the universal construction** of its numbers. -/
theorem isRep_fillingVector (Z : RTTheory k θ' D) (S : DecoratedSurface C) :
    IsRep (DefectTQFT.closedValue Z.map Z.unit)
      fun M : DecoratedCobordism DecoratedSurface.empty S =>
        DefectTQFT.fillingVector Z.map Z.unit M := by
  have key : ∀ a P, Finsupp.linearCombination k
      (pairing (DefectTQFT.closedValue Z.map Z.unit) · P) a =
      Z.unit.inv.hom ((Z.map P).hom (Finsupp.linearCombination k
        (fun M : DecoratedCobordism DecoratedSurface.empty S =>
          DefectTQFT.fillingVector Z.map Z.unit M) a)) := fun a P => by
    rw [Finsupp.apply_linearCombination, Finsupp.apply_linearCombination]
    exact congrArg (Finsupp.linearCombination k · a) (funext fun M => congrArg Z.unit.inv.hom
      (Z.vector_of_isGluing (DecoratedCobordism.exists_isGluing M P).choose_spec))
  exact ⟨Z.isGraphTQFT.2.1.surjective_vector S, fun a => ⟨fun h P => by
    rw [key, h, map_zero, map_zero], fun h => Z.eq_zero_of_forall_value _ fun P =>
      (key a P).symm.trans (h P)⟩⟩

omit [Field k] [Preadditive C] [Linear k C] [BraidedCategory C] in
/-- **Graphs move between equivalent bordisms.** -/
theorem exists_graph_of_isBordismEquiv {S : DecoratedSurface C}
    {V W : BordismB (DecoratedSurface.empty : DecoratedSurface C).surface S.surface}
    [Nonempty V.carrier] {ψ : V.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ W.carrier}
    (hψ : CGP.IsBordismEquiv V W ψ)
    (T : CobordismGraph (S := DecoratedSurface.empty) (S' := S) W) :
    ∃ T₁ : CobordismGraph (S := DecoratedSurface.empty) (S' := S) V,
      T₁.figure.map ψ = T.figure := by
  obtain ⟨ho, -, ε, hε, hout⟩ := hψ
  obtain ⟨T₁, h, -⟩ := ShortProofs.SurgeryHQFT.exists_graph_pullback_right
    (S₀ := (DecoratedSurface.empty : DecoratedSurface C))
    (S₁ := (DecoratedSurface.empty : DecoratedSurface C)) rfl rfl isOpen_univ
    (fun x _ => ψ.isLocalDiffeomorph x) ψ.injective.injOn (fun x _ => ho x)
    (A := ∅) (by rw [compl_empty, image_univ]; exact ψ.surjective.range_eq) (fun _ => trivial)
    (fun y => Filter.eventually_of_mem ((isOpen_lt (Manifold.continuous_halfLineCoord.comp
      continuous_fst) continuous_const).mem_nhds (by
        show Manifold.halfLineCoord (Manifold.halfLineMk 0) < ε
        rwa [Manifold.halfLineCoord_mk_of_nonneg le_rfl])) fun q hq => hout q hq)
    T (fun _ _ _ => id)
  exact ⟨T₁, h⟩

section Model

variable [IsAlgClosed k] {K : Type (v + 1)} [Category.{v} K] [Preadditive K] [Linear k K]
  [MonoidalCategory K] [MonoidalPreadditive K] [MonoidalLinear k K] [BraidedCategory K]
  [RigidCategory K] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [BraidedCategory C] [RigidCategory C] {F : K ⥤ C} [F.Braided] [F.Additive]
  [F.Linear k] [F.IsEquivalence] {θ : 𝟭 K ≅ 𝟭 K} {θ' : 𝟭 C ≅ 𝟭 C} {D : k}
  (hθ : TensorCat.IsModular k θ) (hD : D ^ 2 = TensorCat.premodularDim k θ)
  (h : TensorCat.PreservesTwist F θ θ')

include hθ hD h

/-- **Closed values in the model** of a cobordism coloured by the triples of `F` are those of its
second image. -/
theorem closedValue_fst_eq_snd (Z : RTTheory k θ D) (Z' : RTTheory k θ' D)
    (X : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface (IsoGraph F))
      DecoratedSurface.empty) :
    (pullε (G := IsoGraph.fst) Z.unit).hom ≫
        pullMap (IsoGraph.isRecolouring_fst θ).toIsStrictOnObjects Z.map X ≫
          (pullε (G := IsoGraph.fst) Z.unit).inv =
      DefectTQFT.closedValue Z'.map Z'.unit
        (cobordism (IsoGraph.isRecolouring_snd h).toIsStrictOnObjects X (marks_empty _)
          (marks_empty _)) • 𝟙 (𝟙_ (ModuleCat.{v} k)) := by
  let R₁ := (IsoGraph.isRecolouring_fst (F := F) θ).toIsStrictOnObjects
  let R₂ := (IsoGraph.isRecolouring_snd (F := F) h).toIsStrictOnObjects
  have hval : ∀ X : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C)
      DecoratedSurface.empty, Z'.unit.hom ≫ Z'.map X ≫ Z'.unit.inv =
        DefectTQFT.closedValue Z'.map Z'.unit X • 𝟙 (𝟙_ (ModuleCat.{v} k)) := fun X =>
    ModuleCat.hom_ext (LinearMap.ext_ring (mul_one _).symm)
  refine Eq.trans ?_ ((pullε_pullMap R₂ Z'.map Z'.unit X).trans (hval _))
  refine closed_eq_of_connected (isGraphFunctor R₁ Z.isGraphTQFT.1)
    (isGraphFunctor R₂ Z'.isGraphTQFT.1) (fun X hX => ?_) ?_ X
  · have : Nonempty X.toBordismB.carrier := hX.toNonempty
    rw [pullε_pullMap, pullε_pullMap]
    obtain ⟨T, hT⟩ := X.exists_hasClosedGraph
    obtain ⟨T₁, hT₁, -, hval₁⟩ := SkeinStructure.IsGraphTQFT.closed_weightless Z.isGraphTQFT
      (cobordism R₁ X (marks_empty _) (marks_empty _)) hX
    obtain ⟨T₂, hT₂, -, hval₂⟩ := SkeinStructure.IsGraphTQFT.closed_weightless Z'.isGraphTQFT
      (cobordism R₂ X (marks_empty _) (marks_empty _)) hX
    obtain rfl : T₁ = LatticeConjectures.Skein.mapGraph R₁ T :=
      InManifold.ext_figure (Eq.trans hT₁ (hasClosedGraph R₁ hT).symm)
    obtain rfl : T₂ = LatticeConjectures.Skein.mapGraph R₂ T :=
      InManifold.ext_figure (Eq.trans hT₂ (hasClosedGraph R₂ hT).symm)
    let U : TopologicalSpace.Opens X.toBordismB.carrier := ⊤
    obtain ⟨N, hN, f₀, hf₀⟩ := BordismB.exists_partModel X.toBordismB U isClosed_univ
      (connectedSpace_iff_univ.1 hX)
    have : Nonempty U := ⟨⟨Classical.arbitrary _, trivial⟩⟩
    let d : U ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ X.toBordismB.carrier :=
      IsLocalDiffeomorph.diffeomorphOfBijective (Manifold.isLocalDiffeomorph_subtype_val U)
        ⟨Subtype.val_injective, fun x => ⟨⟨x, trivial⟩, rfl⟩⟩
    have hd : (X.toBordismB.orientation.restrictOpens U).Preserves X.toBordismB.orientation d :=
      X.toBordismB.orientation.restrictOpens_preserves U
    let f := d.symm.trans f₀
    have hf : X.toBordismB.orientation.Preserves N.orientation f := fun x =>
      (hf₀ (d.symm x)).comp (hd.diffeomorph_symm x) (f₀.mdifferentiable (by simp) _)
        (d.symm.mdifferentiable (by simp) _)
    obtain ⟨z, hz₁, hz₂⟩ := exists_isGraphInvariant_fst_snd hθ hD h (T.mapDiffeomorph f hf)
    rw [mapGraph_mapDiffeomorph, isGraphInvariant_mapDiffeomorph_iff] at hz₁ hz₂
    have hfac : ReshetikhinTuraev.anomalyFactor k θ D X.weight =
        ReshetikhinTuraev.anomalyFactor k θ' D X.weight := by
      rw [ReshetikhinTuraev.anomalyFactor, ReshetikhinTuraev.anomalyFactor,
        TensorCat.gaussSum_map k F h]
    exact (hval₁ z hz₁).trans ((congrArg (fun a => (a * z) • 𝟙 _) hfac).trans (hval₂ z hz₂).symm)
  · obtain ⟨Y, hY, hY0⟩ := exists_connected_map_ne_zero hθ hD Z
    obtain ⟨W, hW⟩ := exists_lift R₁ (fun c => ⟨IsoGraph.of F c, rfl⟩)
      (S := DecoratedSurface.empty) (T := DecoratedSurface.empty) (marks_empty _) (marks_empty _)
      rfl rfl Y
    obtain ⟨ψ, -⟩ := id hW
    refine ⟨W, ψ.symm.surjective.connectedSpace ψ.symm.continuous, ?_⟩
    rw [pullε_pullMap]
    exact (congrArg (fun f => Z.unit.hom ≫ f ≫ Z.unit.inv)
      (Z.isGraphTQFT.1.map_congr _ _ hW)).trans_ne hY0

omit h [IsAlgClosed k] [MonoidalPreadditive K] [MonoidalLinear k K] [F.Additive] [F.Linear k]
  [F.IsEquivalence] hθ hD [Preadditive C] [Linear k C] in
/-- **A section of the colours over finitely many** is a level of a theory of the model. -/
theorem exists_isLevel (Z : RTTheory k θ D) {T₀ : Set C} {s : C → K}
    (hs : ∀ c, Nonempty (F.obj (s c) ≅ c)) (hinj : T₀.InjOn s) :
    ∃ (σ : C → IsoGraph F) (τ : K → IsoGraph F),
      IsLevel IsoGraph.snd
        (fun {S T} => pullMap (IsoGraph.isRecolouring_fst (F := F) θ).toIsStrictOnObjects Z.map
          (S := S) (T := T)) (pullε (G := IsoGraph.fst) Z.unit) σ T₀ ∧
      (∀ X, IsoGraph.fst.obj (τ X) = X) ∧
      ∀ S : DecoratedSurface (IsoGraph F), IsLifted IsoGraph.snd σ T₀ S →
        ∀ p ∈ S.marks, p.colour = τ (IsoGraph.fst.obj p.colour) := by
  classical
  let R₁ := (IsoGraph.isRecolouring_fst (F := F) θ).toIsStrictOnObjects
  let σ : C → IsoGraph F := fun c => ⟨s c, c, (hs c).some⟩
  let τ : K → IsoGraph F := fun X =>
    if hX : ∃ c ∈ T₀, s c = X then σ hX.choose else IsoGraph.of F X
  have hτ : ∀ X, IsoGraph.fst.obj (τ X) = X := fun X => by
    by_cases hX : ∃ c ∈ T₀, s c = X
    · exact (congrArg (fun Y : IsoGraph F => Y.left) (dif_pos hX)).trans hX.choose_spec.2
    · exact congrArg (fun Y : IsoGraph F => Y.left) (dif_neg hX)
  have hτσ : ∀ S : DecoratedSurface (IsoGraph F), IsLifted IsoGraph.snd σ T₀ S →
      ∀ p ∈ S.marks, p.colour = τ (IsoGraph.fst.obj p.colour) := fun S hS p hp => by
    obtain ⟨hc, hT⟩ := hS p hp
    have hl : s p.colour.right = p.colour.left :=
      (congrArg (fun Y : IsoGraph F => Y.left) hc).symm
    have hX : ∃ c ∈ T₀, s c = p.colour.left := ⟨_, hT, hl⟩
    have e : hX.choose = p.colour.right :=
      hinj hX.choose_spec.1 hT (hX.choose_spec.2.trans hl.symm)
    show p.colour = if hX : ∃ c ∈ T₀, s c = p.colour.left then σ hX.choose else _
    rw [dif_pos hX]
    exact hc.trans (congrArg σ e).symm
  exact ⟨σ, τ, ⟨fun _ => rfl,
    fun S hS => span_pullMap_eq_top R₁ Z.isGraphTQFT.1 Z.isGraphTQFT.2.1 hτ (hτσ S hS),
    fun S hS => eq_zero_of_forall_pullMap R₁ Z.isGraphTQFT.1 Z.isGraphTQFT.2.1 hτ (hτσ S hS)⟩,
    hτ, hτσ⟩

/-- **One manifold spans** in a theory of a category with a small model, if every finite set of
its objects has objects of the model over it, distinct on the set. -/
theorem span_manifoldVectors_of_model
    (hsec : ∀ T : Set C, T.Finite → ∃ s : C → K, (∀ c, Nonempty (F.obj (s c) ≅ c)) ∧ T.InjOn s)
    (Z : RTTheory k θ' D) (S : DecoratedSurface C) [ConnectedSpace S.surface.carrier]
    (B : BordismB (DecoratedSurface.empty : DecoratedSurface C).surface S.surface)
    [ConnectedSpace B.carrier] :
    Submodule.span k (manifoldVectors Z.map Z.unit B) = ⊤ := by
  obtain ⟨ZK, -⟩ := exists_rtTheory hθ hD
  obtain ⟨s, hs, hinj⟩ := hsec _ (S.finite_marks.image MarkedPoint.colour)
  obtain ⟨σ, τ, hl, hτ, hτσ⟩ := exists_isLevel ZK hs hinj
  let R₁ := (IsoGraph.isRecolouring_fst (F := F) θ).toIsStrictOnObjects
  let R₂ := (IsoGraph.isRecolouring_snd (F := F) h).toIsStrictOnObjects
  have hcongr : ∀ X X' : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C)
      DecoratedSurface.empty, X.IsDiffeomorphic X' →
        DefectTQFT.closedValue Z.map Z.unit X = DefectTQFT.closedValue Z.map Z.unit X' :=
    fun X X' hX => congrArg (fun f => (Z.unit.hom ≫ f ≫ Z.unit.inv).hom (1 : k))
      (Z.isGraphTQFT.1.map_congr _ _ hX)
  have hS := hl.isLifted_liftSurface (S := S) subset_rfl
  obtain ⟨f, hf, hfN⟩ := hl.exists_isRep R₂ (isGraphFunctor R₁ ZK.isGraphTQFT.1) hcongr
    (closedValue_fst_eq_snd hθ hD h ZK Z) hS (hl.marks_liftSurface S)
  obtain ⟨e, he⟩ := (isRep_fillingVector Z S).exists_iso hf
  let S₁ := surface IsoGraph.fst (liftSurface σ S)
  have : ConnectedSpace S₁.surface.carrier := ‹ConnectedSpace S.surface.carrier›
  have hsub : Submodule.span k (manifoldVectors ZK.map ZK.unit (S := S₁) B) ≤
      (Submodule.span k (manifoldVectors Z.map Z.unit B)).map e.hom.hom := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨T, n, rfl⟩
    obtain ⟨N, hN⟩ := exists_lift_of_section R₁ hτ (S := DecoratedSurface.empty)
      (T := liftSurface σ S) (fun _ hp => hp.elim) (hτσ _ hS) (marks_empty _) rfl
      (⟨B, T, n⟩ : DecoratedCobordism DecoratedSurface.empty S₁)
    obtain ⟨ψ, hψ, -, hw⟩ := DecoratedCobordism.IsDiffeomorphic.symm hN
    let M : DecoratedCobordism DecoratedSurface.empty S :=
      cobordism R₂ N (marks_empty _) (hl.marks_liftSurface S)
    obtain ⟨T₁, hT₁⟩ := exists_graph_of_isBordismEquiv (S := S) (V := B) (W := M.toBordismB)
      (ψ := ψ) hψ M.graph
    refine ⟨_, Submodule.subset_span ⟨T₁, n, rfl⟩, ?_⟩
    refine (he _).trans ((hfN N _ ?_).trans ?_)
    · exact DecoratedCobordism.IsDiffeomorphic.symm ⟨ψ, hψ, hT₁, hw⟩
    · have e := (ZK.isGraphTQFT.1.map_congr _ _ hN).symm.trans
        (map_cobordism R₁ ZK.map N (marks_empty _) rfl)
      refine Eq.trans ?_ (congrArg (fun f => (ZK.unit.hom ≫ f).hom (1 : k)) e).symm
      simp [pullε, DefectTQFT.fillingVector]
      rfl
  refine eq_top_iff.2 fun x _ => ?_
  obtain ⟨y, hy, hyx⟩ := hsub ((ShortProofs.SurgeryHQFT.span_manifoldVectors_eq_top hθ hD ZK S₁
    B).ge (Submodule.mem_top (x := e.hom.hom x)))
  exact e.toLinearEquiv.injective hyx ▸ hy

end Model

variable [IsAlgClosed k] (hθ' : TensorCat.IsModular k θ')
  (hD : D ^ 2 = TensorCat.premodularDim k θ') (Z : RTTheory k θ' D)

include hθ' hD

/-- **One manifold spans.**  In a theory of a modular category the vectors of the graphs in one
connected manifold span the space of its boundary, when this is connected. -/
theorem span_manifoldVectors_eq_top (S : DecoratedSurface C) [ConnectedSpace S.surface.carrier]
    (B : BordismB (DecoratedSurface.empty : DecoratedSurface C).surface S.surface)
    [ConnectedSpace B.carrier] :
    Submodule.span k (manifoldVectors Z.map Z.unit B) = ⊤ := by
  obtain ⟨K, iK, iP, iL, iM, iPA, iLA, iB, iR, θK, F, iF, hA, hL, hE, hp, hK, hsec⟩ :=
    TensorCat.exists_spare_modular_model hθ'
  have : TensorCat.IsFusion k C := hθ'.1.1
  obtain ⟨r⟩ := this.toIsMultifusion.toIsMultitensor.rigid
  let _ : RigidCategory C :=
    { toRightRigidCategory := inferInstance, toLeftRigidCategory := r.toLeftRigidCategory }
  exact span_manifoldVectors_of_model hK (hD.trans (TensorCat.premodularDim_map k F hp)) hp hsec Z
    S B

/-- **The graphs in one manifold at one weight span.** -/
theorem span_graphVectors_eq_top (S : DecoratedSurface C) [ConnectedSpace S.surface.carrier]
    (B : BordismB (DecoratedSurface.empty : DecoratedSurface C).surface S.surface)
    [ConnectedSpace B.carrier] (n : ℤ) :
    Submodule.span k (range fun T : CobordismGraph (S := DecoratedSurface.empty) (S' := S) B =>
      DefectTQFT.fillingVector Z.map Z.unit
        (⟨B, T, n⟩ : DecoratedCobordism DecoratedSurface.empty S)) = ⊤ := by
  refine eq_top_iff.2 ((span_manifoldVectors_eq_top hθ' hD Z S B).ge.trans
    (Submodule.span_le.2 ?_))
  rintro _ ⟨T, m, rfl⟩
  obtain ⟨c, hc⟩ := DefectTQFT.MappingCylinder.exists_weightFactor Z.isGraphTQFT.1
  let M : DecoratedCobordism DecoratedSurface.empty S := ⟨B, T, n⟩
  show (Z.unit.hom ≫ Z.map (DefectTQFT.MappingCylinder.reweight M m)).hom (1 : k) ∈ _
  rw [hc, Linear.comp_smul]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨T, rfl⟩)

end FurtherProofs.Orbifold

end
