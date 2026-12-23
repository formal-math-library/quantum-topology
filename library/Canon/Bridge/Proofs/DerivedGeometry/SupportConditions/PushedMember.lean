import Canon.Bridge.Proofs.DerivedGeometry.SupportConditions.AtlasMembership
import Canon.Lemmas.DerivedGeometry.SingularSupport.SupportedRetract
import Canon.Lemmas.DerivedGeometry.SmoothPoints.RelatedClasses
import Canon.Lemmas.DerivedGeometry.SupportConditions.GlobalObjects.Proofs.PushedValue

/-!
# Pushed sheaves in the supported coherent sheaves

A sheaf pushed forward from a strict diagram of modules takes at a level the restriction of
scalars of the module there.  So it is coherent with support in a conical support condition as
soon as, along maps from levels to the members of a finite atlas, the base changes of the
restricted modules are.

See more: Arinkin–Gaitsgory, *Singular support of coherent sheaves and geometric Langlands
conjecture*, Section 9.

## Main results

* `DerivedGeometry.isCoherentWithSupport_δ_zero_iff_of_edge`: base change of an isomorphic module.
* `DerivedGeometry.Prestack.exists_pushedSheaf_mem_supportedCoherent`: membership.
-/

universe u

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory SSet InfinityCat

noncomputable section

namespace DerivedGeometry

/-- A coCartesian edge out of a vertex joined to a module by an invertible edge over a degenerate
edge of algebras is replaced by one out of the module, with the same end. -/
theorem exists_isCoCartesianEdge_of_edge {k : Type u} [CommRing k] [Algebra ℚ k]
    {R S : {R : CommDGAlgCat.{u} k // IsSemifree R}} (φ : R.1 ⟶ S.1)
    {x : (moduleFamily k) _⦋0⦌}
    {X : SemifreeModule R.1.obj} (e : SSet.Edge x (tupleVertex (oneTuple R X)))
    (he : IsInvertibleEdge e)
    (hp : (moduleFamilyProj k).app _ e.edge =
      (DGAlgebra k ⊗ NFin.{u + 1} : SSet.{u + 1}).σ 0 (algebraVertex R, NFin.pt.{u + 1} 1))
    {w : (moduleFamily k) _⦋1⦌} (hw : IsCoCartesianEdge (moduleFamilyProj k) w)
    (hwp : (moduleFamilyProj k).app _ w = ((algebraEdge φ).edge, NFin.{u + 1}.σ 0 (NFin.pt 1)))
    (hs : (moduleFamily k).δ 1 w = x) :
    ∃ v : (moduleFamily k) _⦋1⦌, IsCoCartesianEdge (moduleFamilyProj k) v ∧
      (moduleFamilyProj k).app _ v = ((algebraEdge φ).edge, NFin.{u + 1}.σ 0 (NFin.pt 1)) ∧
      (moduleFamily k).δ 1 v = tupleVertex (oneTuple R X) ∧
      (moduleFamily k).δ 0 v = (moduleFamily k).δ 0 w := by
  have := quasicategory_dgAlgebra k
  have := quasicategory_tensorObj (DGAlgebra k) NFin.{u + 1}
  have := quasicategory_moduleFamily k
  let B := (DGAlgebra k ⊗ NFin.{u + 1} : SSet.{u + 1})
  have hq := innerFibration_moduleFamilyProj k
  have hc := isCoCartesianEdge_of_isInvertibleEdge hq e ((isInvertibleEdge_iff_edge e).1 he)
  obtain ⟨σ, h₂, h₁, hσ⟩ := hc.exists_two_simplex w (hs.trans e.src_eq.symm)
    (B.σ 0 ((moduleFamilyProj k).app _ w))
    ((B.δ_comp_σ_of_gt_apply (i := 1) (j := 0) (by decide) _).trans ((congrArg (B.σ 0)
      ((congrArg (B.δ 1) hwp).trans (show B.δ 1 ((algebraEdge φ).edge, _) =
        (algebraVertex R, NFin.pt.{u + 1} 1) from Prod.ext (algebraEdge φ).src_eq
          (NFin.{u + 1}.δ_comp_σ_succ_apply (i := (0 : Fin 1)) _)))).trans hp.symm))
    (B.δ_comp_σ_succ_apply (0 : Fin 2) _)
  refine ⟨(moduleFamily k).δ 0 σ,
    IsCoCartesianEdge.second_of_triangle hq σ (h₂.symm ▸ hc) (h₁.symm ▸ hw), ?_, ?_, ?_⟩
  · refine (SSet.δ_naturality_apply _ 0 σ).trans ((congrArg (fun t => B.δ 0 t) hσ).trans ?_)
    exact (B.δ_comp_σ_self_apply (0 : Fin 2) _).trans hwp
  · refine ((moduleFamily k).δ_comp_δ_apply (i := (0 : Fin 2)) (j := 1) (by decide) σ).symm.trans ?_
    exact (congrArg ((moduleFamily k).δ 0) h₂).trans e.tgt_eq
  · exact ((moduleFamily k).δ_comp_δ_self_apply (i := (0 : Fin 2)) σ).trans
      (congrArg ((moduleFamily k).δ 0) h₁)

/-- The target of a coCartesian edge over a map of algebras is coherent with prescribed support
exactly when the base change is, of any module joined to its source by an invertible edge over a
degenerate edge of algebras. -/
theorem isCoherentWithSupport_δ_zero_iff_of_edge {k : Type u} [CommRing k] [Algebra ℚ k]
    {R S : {R : CommDGAlgCat.{u} k // IsSemifree R}} (φ : R.1 ⟶ S.1)
    {N : Set (PrimeSpectrum (DG.SingularityRing S.1))} {x : (moduleFamily k) _⦋0⦌}
    {X : SemifreeModule R.1.obj} (e : SSet.Edge x (tupleVertex (oneTuple R X)))
    (he : IsInvertibleEdge e)
    (hp : (moduleFamilyProj k).app _ e.edge =
      (DGAlgebra k ⊗ NFin.{u + 1} : SSet.{u + 1}).σ 0 (algebraVertex R, NFin.pt.{u + 1} 1))
    {w : (moduleFamily k) _⦋1⦌} (hw : IsCoCartesianEdge (moduleFamilyProj k) w)
    (hwp : (moduleFamilyProj k).app _ w = ((algebraEdge φ).edge, NFin.{u + 1}.σ 0 (NFin.pt 1)))
    (hs : (moduleFamily k).δ 1 w = x) :
    IsCoherentWithSupport S N ((moduleFamily k).δ 0 w) ↔
      (X.baseChange φ.hom).toDGModule.IsCoherent ∧
        DG.mapSupport (X.baseChange φ.hom) ⊆ N := by
  obtain ⟨v, hv, hvp, hv₁, hv₀⟩ := exists_isCoCartesianEdge_of_edge φ e he hp hw hwp hs
  rw [← hv₀]
  exact isCoherentWithSupport_δ_zero_iff_of_isCoCartesianEdge φ hv hvp hv₁

namespace Prestack

variable {k : Type u} [Field k] [CharZero k] {Y : Prestack k} {N : SupportCondition Y}
  {J : Type (u + 1)} [SmallCategory J]

/-- **A pushed sheaf is coherent with support in a conical support condition when the base
changes of the restricted modules to the members of a finite atlas are**, for a prestack whose
smooth affines are quasi-smooth of finite type. -/
theorem exists_pushedSheaf_mem_supportedCoherent
    (hT : InfinityCat.IsEquivalence (toAnimated k)) (hN : IsConicalSupportCondition Y N)
    (hft : ∀ y : (smoothPoints Y : SSet.{u + 1}) _⦋0⦌, Algebra.FiniteType k
      (CommDGAlgCat.zeroHomology (algebraOf ((smoothPoints.algebra Y).app _ y)).1))
    (hqs : ∀ y : (smoothPoints Y : SSet.{u + 1}) _⦋0⦌,
      DG.IsQuasiSmoothAlgebra (algebraOf ((smoothPoints.algebra Y).app _ y)))
    (hfin : ∀ (y : (smoothPoints Y : SSet.{u + 1}) _⦋0⦌) (m : ℤ),
      (DGModule.self (algebraOf ((smoothPoints.algebra Y).app _ y)).1.obj).HasFiniteHomology m)
    {ι : Type (u + 1)} [Finite ι] (u : ι → (smoothPoints Y : SSet.{u + 1}) _⦋0⦌)
    (hsurj : IsJointlySurjective (animatedAlgebras.piZero k) Y.proj
      fun i => (dgPoints.point Y).app _ (u i).1)
    (L : nerve J ⟶ (dgPoints Y : SSet.{u + 1}))
    (hd : MarkedPair.Descends (moduleFamilyProj k)
      (MarkedPair.baseAt (dgPoints.algebra Y ▷ NFin.{u + 1}) (NFin.pt.{u + 1} 1)) L)
    (D : J ⥤ DGModulePair k) (P : J → Prop) (hP : ∀ b, ∃ a, P a ∧ Nonempty (a ⟶ b))
    (H : nerve J ⊗ Δ[1] ⟶ DGAlgebra k) (h₀ : ι₀ ≫ H = L ≫ dgPoints.algebra Y)
    (h₁ : ι₁ ≫ H = CoherentNerve.nerveToCoherent
      ((D ⋙ DGModulePair.toAlgebra k) ⋙ algebraConstantForms k))
    (hflat : ∀ {a b : J} (f : a ⟶ b), P a → ∀ (i : Fin 2)
      {R S : {R : CommDGAlgCat.{u} k // IsSemifree R}} (φ : R.1 ⟶ S.1),
      (algebraEdge φ).edge = (lift (𝟙 (nerve J)) (SSet.const (stdSimplex.obj₀Equiv.symm i)) ≫
        H).app (op ⦋1⦌) (ComposableArrows.mk₁ f) → CommDGAlgCat.IsFlatMap φ)
    (hzero : ∀ (j : (nerve J) _⦋0⦌) {R S : {R : CommDGAlgCat.{u} k // IsSemifree R}}
      (φ : R.1 ⟶ S.1), (algebraEdge φ).edge =
        SSet.yonedaEquiv (lift (SSet.const j) (𝟙 Δ[1]) ≫ H) →
          Function.Bijective (CommDGAlgCat.zeroHomologyMap φ))
    (hbc : ∀ {a b : J} (f : a ⟶ b), P a → DGModule.quasiIsomorphisms _
      (DGModule.baseChangeLift _ ((DGModulePair.resolution k).map (D.map f)).map))
    (j : ι → J) {R : ι → {R : CommDGAlgCat.{u} k // IsSemifree R}}
    (e : ∀ i, SSet.Edge (L.app (op ⦋0⦌) (nerveEquiv.symm (j i))) (u i).1)
    (ψ : ∀ i, (R i).1 ⟶ (algebraOf ((smoothPoints.algebra Y).app _ (u i))).1)
    (hψ : ∀ i, (dgPoints.algebra Y).app _ (e i).edge = (algebraEdge (ψ i)).edge)
    (φ : ∀ i, (R i).1 ⟶ (D.obj (j i)).alg.1)
    (hφ : ∀ i, SSet.yonedaEquiv (lift (SSet.const (nerveEquiv.symm (j i))) (𝟙 Δ[1]) ≫ H) =
      (algebraEdge (φ i)).edge)
    (hres : ∀ i (X : SemifreeModule (R i).1.obj)
      (q : X.toDGModule ⟶ (D.obj (j i)).module.restrictScalars (φ i).hom),
      DGModule.quasiIsomorphisms _ q → (X.baseChange (ψ i).hom).toDGModule.IsCoherent ∧
        DG.mapSupport (X.baseChange (ψ i).hom) ⊆ N (u i)) :
    ∃ (F : (QCoh Y : SSet.{u + 1}) _⦋0⦌)
      (σ : nerve J ⊗ Δ[1] ⟶ (singleModules k : SSet.{u + 1})),
      F ∈ (supportedCoherent Y N).obj (op ⦋0⦌) ∧
      σ ≫ moduleOneProj k = H ∧ ι₁ ≫ σ ≫ (singleModules k).ι = DGModulePair.sectionMap D ∧
      (∀ a : (nerve J) _⦋0⦌, SSet.IsCartesianEdge (moduleOneProj k)
        (SSet.yonedaEquiv (lift (SSet.const a) (𝟙 Δ[1]) ≫ σ))) ∧
      ∀ a : (nerve J) _⦋0⦌,
        ∃ e : Edge ((evaluation Y (L.app _ a) ≫ (Mod _).ι).app _ F.1)
          ((ι₀ ≫ σ ≫ (singleModules k).ι).app _ a), IsInvertibleEdge e ∧
            (moduleFamilyProj k).app _ e.edge = (DGAlgebra k ⊗ NFin.{u + 1} : SSet.{u + 1}).σ 0
              ((moduleFamilyProj k).app _ ((ι₀ ≫ σ ≫ (singleModules k).ι).app _ a)) := by
  obtain ⟨F, σ, hσ, hσ₁, hc, hF⟩ :=
    DGModulePair.exists_pushedSheaf Y L hd D P hP H h₀ h₁ hflat hzero hbc
  refine ⟨F, σ, mem_supportedCoherent_of_atlas hT hN hft hqs hfin u hsurj fun i => ?_, hσ, hσ₁,
    hc, hF⟩
  obtain ⟨X, q, hq, hX⟩ :=
    DGModulePair.exists_resolution_pushedValue D hσ hσ₁ (j i) (hc _) (hφ i)
  have hF' := hF (nerveEquiv.symm (j i))
  obtain ⟨w, hw, hwp, hw₁, hw₀⟩ := exists_isCoCartesianEdge_sectionValue F (ψ i) (e i) (hψ i)
  have hbase : (moduleFamilyProj k).app (op ⦋0⦌) (tupleVertex (oneTuple (R i) X)) =
      (algebraVertex (R i), NFin.pt.{u + 1} 1) :=
    Prod.ext
      ((vertex_mem_fibre_iff (moduleFamilyToAlgebra k) _ _).1 (moduleObject _ X).1.2)
      ((vertex_mem_fibre_iff (modProj _) _ _).1 (moduleObject _ X).2)
  rw [hX, hbase] at hF'
  obtain ⟨g, hg, hb⟩ := hF'
  rw [← hw₀]
  exact (isCoherentWithSupport_δ_zero_iff_of_edge (ψ i) g hg hb hw hwp
    (hw₁.trans (sectionValue_eq_underlyingEvaluation _ _))).2 (hres i X q hq)

end Prestack

end DerivedGeometry

end
