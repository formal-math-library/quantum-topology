import Canon.Bridge.Proofs.DerivedGeometry.SupportConditions.SupportedModulesFamily
import Canon.Lemmas.DerivedGeometry.SingularSupport.SmoothLocality
import Canon.Lemmas.DerivedGeometry.HomotopyGroups.ToAnimatedSmooth
import Canon.Lemmas.DerivedGeometry.SmoothDescent.AtlasPair
import Canon.Lemmas.DerivedGeometry.SmoothPoints.RelatedClasses
import Canon.Lemmas.HigherCat.DeltaPowerTruthValues

/-!
# Membership in the supported coherent sheaves is read on an atlas

Along a map of dg points the value of a sheaf is base changed.  Coherence with singular support in
a conical support condition ascends along smooth maps and descends along finitely many jointly
surjective ones, and any affine smooth over the prestack is covered by affines smooth over it and
over the members of a finite atlas.  So a sheaf is coherent with that support as soon as it is
so on the atlas.

See more: Arinkin–Gaitsgory, *Singular support of coherent sheaves and geometric Langlands
conjecture*, Section 8.

## Main results

* `DerivedGeometry.Prestack.exists_isCoCartesianEdge_sectionValue`: values along maps.
* `DerivedGeometry.Prestack.mem_supportedCoherent_of_atlas`: membership from an atlas.
-/

universe u

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory SSet InfinityCat

noncomputable section

namespace DerivedGeometry.Prestack

variable {k : Type u} [CommRing k] [Algebra ℚ k] {Y : Prestack k}

/-- The values of a sheaf at the two ends of a map of dg points are joined by a coCartesian edge
of modules over the map of algebras. -/
theorem exists_isCoCartesianEdge_sectionValue (F : (QCoh Y : SSet.{u + 1}) _⦋0⦌)
    {R S : {R : CommDGAlgCat.{u} k // IsSemifree R}} (φ : R.1 ⟶ S.1)
    {y z : (dgPoints Y : SSet.{u + 1}) _⦋0⦌} (e : SSet.Edge y z)
    (hφ : (dgPoints.algebra Y).app _ e.edge = (algebraEdge φ).edge) :
    ∃ w : (moduleFamily k) _⦋1⦌, IsCoCartesianEdge (moduleFamilyProj k) w ∧
      (moduleFamilyProj k).app _ w = ((algebraEdge φ).edge, NFin.{u + 1}.σ 0 (NFin.pt 1)) ∧
      (moduleFamily k).δ 1 w = sectionValue Y F y ∧
        (moduleFamily k).δ 0 w = sectionValue Y F z := by
  let s : (dgPoints Y : SSet.{u + 1}) ⟶ moduleFamily k := (homVertexEquiv _ _).symm F.1.1.1
  have hval : ∀ x, sectionValue Y F x = s.app _ x := fun x => by
    have h := homVertexEquiv_symm_app_eq_lift_comp_uncurry
      ((QCoh Y).ι ≫ (QCohTensor Y).ι ≫ fst _ _) F
    refine Eq.trans ?_ (congrArg (fun f : (dgPoints Y : SSet.{u + 1}) ⟶ moduleFamily k =>
      f.app (op ⦋0⦌) x) h).symm
    exact congrArg (fun G => (qcohEvaluation Y).app _ (x, G))
      (InfinityCat.const_app_vertex F x).symm
  have hs : s ≫ moduleFamilyProj k =
      lift (𝟙 _) (SSet.const (NFin.pt 1)) ≫ dgPoints.algebra Y ▷ NFin.{u + 1} := by
    have h : ((ihom (dgPoints Y : SSet.{u + 1})).map (moduleFamilyProj k)).app (op ⦋0⦌) F.1.1.1 =
        (MonoidalClosed.curry (dgPoints.algebra Y ▷ NFin.{u + 1})).app (op ⦋0⦌) F.1.1.2 := F.1.2.1
    have ht : F.1.1.2 = NFin.pt 1 := (vertex_mem_fibre_iff _ _ _).1 F.2
    rw [ht] at h
    refine Eq.trans (congrArg (homVertexEquiv _ _).symm h) ?_
    rw [homVertexEquiv_symm_app_eq_lift_comp_uncurry, MonoidalClosed.uncurry_curry]
  have hwp : (moduleFamilyProj k).app _ (s.app _ e.edge) =
      ((algebraEdge φ).edge, NFin.{u + 1}.σ 0 (NFin.pt 1)) := by
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app hs (op ⦋1⦌)) e.edge).trans ?_
    exact Prod.ext hφ (const_app_one (NFin.pt.{u + 1} 1) e.edge)
  refine ⟨s.app _ e.edge, (vertex_mem_fullSubcomplex_iff _).1 F.1.2.2 e.edge, hwp, ?_, ?_⟩
  · rw [hval, ← SSet.δ_naturality_apply, e.src_eq]
  · rw [hval, ← SSet.δ_naturality_apply, e.tgt_eq]

/-- The value of a sheaf at a dg point over an algebra is a module over it. -/
theorem exists_sectionValue_eq (F : (QCoh Y : SSet.{u + 1}) _⦋0⦌)
    {R : {R : CommDGAlgCat.{u} k // IsSemifree R}} {y : (dgPoints Y : SSet.{u + 1}) _⦋0⦌}
    (hy : (dgPoints.algebra Y).app _ y = algebraVertex R) :
    ∃ M : SemifreeModule R.1.obj, sectionValue Y F y = tupleVertex (oneTuple R M) := by
  obtain ⟨w, -, hwp, h₁, -⟩ := exists_isCoCartesianEdge_sectionValue F (𝟙 R.1) (SSet.Edge.id y)
    ((SSet.σ_naturality_apply _ 0 y).trans ((congrArg _ hy).trans (algebraEdge_id_edge_eq R).symm))
  rw [← h₁]
  refine exists_oneTuple_of_proj_eq ?_
  rw [SSet.δ_naturality_apply, hwp]
  exact Prod.ext (algebraEdge _).src_eq (NFin.{u + 1}.δ_comp_σ_succ_apply (i := (0 : Fin 1)) _)

omit [Algebra ℚ k] in
/-- An edge of the affines smooth over a prestack has a map of algebras. -/
theorem exists_algebraEdge_smoothPoints {y z : (smoothPoints Y : SSet.{u + 1}) _⦋0⦌}
    (e : SSet.Edge y z) :
    ∃ φ : (algebraOf ((smoothPoints.algebra Y).app _ y)).1 ⟶
        (algebraOf ((smoothPoints.algebra Y).app _ z)).1,
      (algebraEdge φ).edge = (smoothPoints.algebra Y).app _ e.edge :=
  exists_algebraEdge_eq (SSet.Edge.mk (e.map (smoothPoints.algebra Y)).edge
    ((e.map (smoothPoints.algebra Y)).src_eq.trans (algebraVertex_algebraOf _).symm)
    ((e.map (smoothPoints.algebra Y)).tgt_eq.trans (algebraVertex_algebraOf _).symm))

variable [IsNoetherianRing k] {N : SupportCondition Y}

/-- **A sheaf is coherent with support in a conical support condition as soon as it is so on a
finite atlas**, for a prestack whose smooth affines are quasi-smooth of finite type. -/
theorem mem_supportedCoherent_of_atlas (hT : InfinityCat.IsEquivalence (toAnimated k))
    (_ : IsConicalSupportCondition Y N)
    (hft : ∀ y : (smoothPoints Y : SSet.{u + 1}) _⦋0⦌, Algebra.FiniteType k
      (CommDGAlgCat.zeroHomology (algebraOf ((smoothPoints.algebra Y).app _ y)).1))
    (hqs : ∀ y : (smoothPoints Y : SSet.{u + 1}) _⦋0⦌,
      DG.IsQuasiSmoothAlgebra (algebraOf ((smoothPoints.algebra Y).app _ y)))
    (hfin : ∀ (y : (smoothPoints Y : SSet.{u + 1}) _⦋0⦌) (m : ℤ),
      (DGModule.self (algebraOf ((smoothPoints.algebra Y).app _ y)).1.obj).HasFiniteHomology m)
    {ι : Type (u + 1)} [Finite ι] (u : ι → (smoothPoints Y : SSet.{u + 1}) _⦋0⦌)
    (hsurj : IsJointlySurjective (animatedAlgebras.piZero k) Y.proj
      fun i => (dgPoints.point Y).app _ (u i).1)
    {F : (QCoh Y : SSet.{u + 1}) _⦋0⦌}
    (hF : ∀ i, IsCoherentWithSupport (algebraOf ((smoothPoints.algebra Y).app _ (u i))) (N (u i))
      (sectionValue Y F (u i).1)) :
    F ∈ (supportedCoherent Y N).obj (op ⦋0⦌) := by
  refine (vertex_mem_fullSubcomplex_iff F).2 fun y => ?_
  obtain ⟨z, e, e', hs⟩ := exists_smooth_pair hT u y hsurj
  choose φ hφ using fun i => exists_algebraEdge_smoothPoints (e i)
  have hsm : ∀ {a b : (smoothPoints Y : SSet.{u + 1}) _⦋0⦌} (f : SSet.Edge a b)
      {χ : (algebraOf ((smoothPoints.algebra Y).app _ a)).1 ⟶
        (algebraOf ((smoothPoints.algebra Y).app _ b)).1},
      (algebraEdge χ).edge = (smoothPoints.algebra Y).app _ f.edge →
        CommDGAlgCat.IsFlatMap χ ∧ (CommDGAlgCat.zeroHomologyMap χ).toRingHom.Smooth :=
    fun f _ h => isFlatMap_and_smooth_of_smoothPoints f h
  have := hft
  -- descend to `y`
  obtain ⟨L, hL⟩ := exists_sectionValue_eq F (y := y.1)
    (R := algebraOf ((smoothPoints.algebra Y).app _ y)) (algebraVertex_algebraOf _).symm
  rw [hL]
  refine (isCoherentWithSupport_moduleObject_iff L).2 ?_
  have hz : ∀ i, (L.baseChange (φ i).hom).toDGModule.IsCoherent ∧
      DG.mapSupport (L.baseChange (φ i).hom) ⊆ N (z i) := by
    intro i
    -- ascend from the atlas
    obtain ⟨ψ, hψ⟩ := exists_algebraEdge_smoothPoints (e' i)
    obtain ⟨w, hw, hwp, hw₁, hw₀⟩ :=
      exists_isCoCartesianEdge_sectionValue F ψ ((e' i).map (smoothPoints Y).ι) hψ.symm
    obtain ⟨M, hM⟩ := exists_sectionValue_eq F (y := (u i).1)
      (R := algebraOf ((smoothPoints.algebra Y).app _ (u i))) (algebraVertex_algebraOf _).symm
    have hF' := hF i
    rw [hM] at hF'
    obtain ⟨hMc, hMs⟩ := (isCoherentWithSupport_moduleObject_iff M).1 hF'
    have : IsNoetherianRing (algebraOf ((smoothPoints.algebra Y).app _ (u i))).1.zeroHomology :=
      Algebra.FiniteType.isNoetherianRing k _
    have hb : (M.baseChange ψ.hom).toDGModule.IsCoherent ∧
        DG.mapSupport (M.baseChange ψ.hom) ⊆ N (z i) :=
      isCoherent_and_mapSupport_baseChange
        (hsm (e' i) hψ).1 (hfin (u i)) hMc
        (tangentClassMap_bijective (algebraOf _).2 (algebraOf _).2 (hqs (u i)) (hqs (z i))
          (hsm (e' i) hψ).1 (hsm (e' i) hψ).2)
        (fun _ _ => N.mem_iff_of_liesOver (e' i) hψ) hMs
    have h := (isCoherentWithSupport_δ_zero_iff_of_isCoCartesianEdge ψ hw hwp
      (hw₁.trans hM) (N := N (z i))).2 hb
    obtain ⟨v, hv, hvp, hv₁, hv₀⟩ :=
      exists_isCoCartesianEdge_sectionValue F (φ i) ((e i).map (smoothPoints Y).ι) (hφ i).symm
    exact (isCoherentWithSupport_δ_zero_iff_of_isCoCartesianEdge (φ i) hv hvp
      (hv₁.trans hL) (N := N (z i))).1 (hv₀.trans hw₀.symm ▸ h)
  refine isCoherent_and_mapSupport_of_baseChange
    (algebraOf ((smoothPoints.algebra Y).app _ y)).2 (hqs y) (hfin y)
    (fun i => (algebraOf ((smoothPoints.algebra Y).app _ (z i))).2) (fun i => hqs (z i)) φ
    (fun i => (hsm (e i) (hφ i)).1) (fun i => (hsm (e i) (hφ i)).2) (fun p => ?_)
    (fun i _ _ => N.mem_iff_of_liesOver (e i) (hφ i)) (fun i => (hz i).1) fun i => (hz i).2
  obtain ⟨m, hm⟩ := exists_primeMap (R := algebraOf ((smoothPoints.algebra Y).app _ y))
    (y.1.2.trans (congrArg ((toAnimated k).app _) (algebraVertex_algebraOf _).symm))
  obtain ⟨i, hi⟩ := hs (m p)
  exact ⟨i, hm _ (φ i) _ ((((e i).map (smoothPoints Y).ι).map (dgPoints.point Y)).map Y.proj)
    (((e i).edge.1.2 : _ = _).trans (congrArg ((toAnimated k).app _) (hφ i).symm)) p hi⟩

end DerivedGeometry.Prestack

end
