import Canon.Bridge.Proofs.DerivedGeometry.ClosedSupport.PairSquares
import Canon.Lemmas.DerivedGeometry.ClosedSupport.CellTransport
import Canon.Lemmas.DerivedGeometry.DGModule.ModuleOneTransport
import Canon.Lemmas.InfinityCat.BaseChange
import Canon.Lemmas.InfinityCat.Proofs.UniversalAlongTransports

/-!
# Universal arrows to the end of sections along base change

The fibres of the family of single modules are those of the family of modules at one position, and
base change is a transport of them.  So an arrow of sections whose image is a universal arrow to
base change, at the section of a module and its base change, is universal along restriction to the
end.

## Main results

* `DerivedGeometry.isUniversalAlong_baseChange`.
-/

universe u

open CategoryTheory Opposite Simplicial SSet MonoidalCategory CartesianMonoidalCategory InfinityCat
  InfinityCat.MarkedPair

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [CommRing k] [Algebra ℚ k]
  {R S : {R : CommDGAlgCat.{u} k // IsSemifree R}}

/-- A module, as a vertex of the fibre of single modules. -/
def singleFibreVertex (R : {R : CommDGAlgCat.{u} k // IsSemifree R}) (M : SemifreeModule R.1.obj) :
    (InfinityCat.fibre (moduleOneProj k) (algebraVertex R) : SSet.{u + 1}) _⦋0⦌ :=
  (moduleOneFibreIso R).hom.app _ (moduleFibreVertex R M)

omit [Algebra ℚ k] in
/-- The component of the transport at a module is its base change edge. -/
theorem yonedaEquiv_baseChangeTransport (φ : R.1 ⟶ S.1) (M : SemifreeModule R.1.obj) :
    SSet.yonedaEquiv (lift (SSet.const (moduleFibreVertex R M)) (𝟙 Δ[1]) ≫
      baseChangeTransport φ) = baseChangeEdge φ 1 fun _ => M := by
  let T : EnrichedFunctor SSet.{u} (SimplicialThickening (ULift.{u} (Fin 1)))
    (semifreeModules R).Obj := (semifreeFibreIso R).inv.app _ (moduleFibreVertex R M)
  have hT : (T.obj ⟨⟨0⟩⟩ : SemifreeModule R.1.obj) = M :=
    congrArg (fun T' : EnrichedFunctor SSet.{u} (SimplicialThickening (ULift.{u} (Fin 1)))
        (semifreeModules R).Obj => (show SemifreeModule R.1.obj from T'.obj ⟨⟨0⟩⟩))
      ((ConcreteCategory.congr_hom ((semifreeFibreIso R).hom_inv_id_app (op ⦋0⦌)) _ :) :
        T = CoherentNerve.vertexOf (moduleObj M))
  refine Eq.trans ?_ (congrArg (fun N => baseChangeEdge φ 1 fun _ => N) hT)
  refine Eq.trans ?_ (CoherentNerve.transformation_app_edge _ (isNatural_baseChangeHom φ) T)
  rw [yonedaEquiv_comp, yonedaEquiv_lift_const_id]
  change (baseChangeHomotopy φ).app _ ((semifreeFibreIso R).inv.app _
    ((InfinityCat.fibre (moduleFamilyProj k) (modulePoint R) : SSet.{u + 1}).σ 0
      (moduleFibreVertex R M)), stdSimplex.objMk₁ 1) = _
  rw [SSet.σ_naturality_apply]
  rfl

/-- Universality along a transport, the ends of the edge named. -/
theorem isUniversalAlong_of_transport_named {E S' : SSet.{u + 1}} [Quasicategory S'] {q : E ⟶ S'}
    (hq : IsCoCartesianFibration q) {γ : (Δ[1] : SSet.{u + 1}) ⟶ S'} {C D : SSet.{u + 1}}
    {G : C ⟶ D} {a : C ⟶ sectionsOver q γ} {c : D ⟶ sectionsOver q (edgeEnd ≫ γ)}
    (h : G ≫ c = a ≫ restriction q edgeEnd (rfl : edgeEnd ≫ γ = _)) {s t : S' _⦋0⦌}
    (hs : γ.app _ (stdSimplex.obj₀Equiv.symm 0) = s)
    (ht : γ.app _ (stdSimplex.obj₀Equiv.symm 1) = t)
    (P : (InfinityCat.fibre q s : SSet.{u + 1}) ⊗ Δ[1] ⟶ E)
    (hP : P ≫ q = snd _ _ ≫ γ) (hP₀ : ι₀ ≫ P = (InfinityCat.fibre q s).ι)
    (hPc : ∀ x : (InfinityCat.fibre q s : SSet.{u + 1}) _⦋0⦌,
      IsCoCartesianEdge q (SSet.yonedaEquiv (lift (SSet.const x) (𝟙 Δ[1]) ≫ P)))
    (F : (InfinityCat.fibre q s : SSet.{u + 1}) ⟶ InfinityCat.fibre q t)
    (hF : F ≫ (InfinityCat.fibre q t).ι = ι₁ ≫ P)
    {A : (InfinityCat.fibre q s : SSet.{u + 1}) _⦋0⦌}
    {X : (InfinityCat.fibre q t : SSet.{u + 1}) _⦋0⦌}
    {e : Edge X (F.app _ A)} (he : IsUniversalArrow F e) {x : C _⦋0⦌} {w : D _⦋0⦌}
    (hx : InfinityCat.sectionsAt.value q _ _ (a.app _ x) = lift (SSet.const A) (𝟙 Δ[1]) ≫ P)
    (ε : Edge w (G.app _ x))
    (hε : ((sectionsOverValue q (edgeEnd ≫ γ) (stdSimplex.obj₀Equiv.symm 0)).app _
      (c.app _ ε.edge)).1 = e.edge.1) :
    IsUniversalAlong a c (restriction q edgeEnd (rfl : edgeEnd ≫ γ = _)) ε := by
  subst hs ht
  exact isUniversalAlong_of_transport hq h P hP hP₀ hPc F hF he hx ε hε

/-- **Universal arrows to base change are universal along restriction to the end.** -/
theorem isUniversalAlong_baseChange (φ : R.1 ⟶ S.1) {γ : (Δ[1] : SSet.{u + 1}) ⟶ DGAlgebra k}
    (hγ : γ = SSet.yonedaEquiv.symm (algebraEdge φ).edge) {C D : SSet.{u + 1}} {G : C ⟶ D}
    {a : C ⟶ sectionsOver (moduleOneProj k) γ}
    {c : D ⟶ sectionsOver (moduleOneProj k) (edgeEnd ≫ γ)}
    (h : G ≫ c = a ≫ restriction (moduleOneProj k) edgeEnd (rfl : edgeEnd ≫ γ = _))
    {Y : SemifreeModule S.1.obj} {M : SemifreeModule R.1.obj}
    {e : Edge (moduleFibreVertex S Y) ((fibreBaseChange φ).app _ (moduleFibreVertex R M))}
    (he : IsUniversalArrow (fibreBaseChange φ) e) {x : C _⦋0⦌} {w : D _⦋0⦌}
    (hx : (SSet.yonedaEquiv
      (InfinityCat.sectionsAt.value (moduleOneProj k) _ _ (a.app _ x))).1 =
        baseChangeEdge φ 1 fun _ => M)
    (ε : Edge w (G.app _ x))
    (hε : ((sectionsOverValue (moduleOneProj k) (edgeEnd ≫ γ) (stdSimplex.obj₀Equiv.symm 0)).app _
      (c.app _ ε.edge)).1.1 = e.edge.1) :
    IsUniversalAlong a c (restriction (moduleOneProj k) edgeEnd (rfl : edgeEnd ≫ γ = _)) ε := by
  have := quasicategory_dgAlgebra k
  have hM := isCoCartesianFibration_moduleFamilyProj k
  have hq : IsCoCartesianFibration (moduleOneProj k) :=
    IsCoCartesianFibration.of_isPullback isPullback_moduleOneProj hM
  have hs : γ.app _ (stdSimplex.obj₀Equiv.symm 0) = algebraVertex R :=
    hγ ▸ (yonedaEquiv_symm_app_zero _).trans (algebraEdge φ).src_eq
  have ht : γ.app _ (stdSimplex.obj₀Equiv.symm 1) = algebraVertex S :=
    hγ ▸ (yonedaEquiv_symm_app_one _).trans (algebraEdge φ).tgt_eq
  have hqf : ∀ B : {R : CommDGAlgCat.{u} k // IsSemifree R},
      Quasicategory (InfinityCat.fibre (moduleFamilyProj k) (modulePoint B) : SSet.{u + 1}) :=
    fun B => by
      have := hM.1
      exact quasicategory_fibre _ _
  have hqo : ∀ B : {R : CommDGAlgCat.{u} k // IsSemifree R},
      Quasicategory (InfinityCat.fibre (moduleOneProj k) (algebraVertex B) : SSet.{u + 1}) :=
    fun B => by
      have := hq.1
      exact quasicategory_fibre _ _
  have := hqf R
  have := hqf S
  have := hqo R
  have := hqo S
  let A := singleFibreVertex R M
  let e₁ : Edge ((moduleOneFibreIso S).hom.app _ (moduleFibreVertex S Y))
      ((moduleOneBaseChange φ).app _ A) :=
    Edge.mk ((moduleOneFibreIso S).hom.app _ e.edge) (e.map (moduleOneFibreIso S).hom).src_eq
      ((e.map (moduleOneFibreIso S).hom).tgt_eq.trans (ConcreteCategory.congr_hom
        (NatTrans.congr_app (moduleOneFibreIso_hom_comp_moduleOneBaseChange φ) (op ⦋0⦌)) _).symm)
  have he₁ : IsUniversalArrow (moduleOneBaseChange φ) e₁ :=
    IsUniversalArrow.of_isos (moduleOneFibreIso R) (moduleOneFibreIso S)
      (moduleOneFibreIso_hom_comp_moduleOneBaseChange φ) he e₁ rfl
  refine isUniversalAlong_of_transport_named hq h hs ht (moduleOneTransport φ)
    ((moduleOneTransport_comp_proj φ).trans (by rw [hγ])) (ι₀_comp_moduleOneTransport φ)
    (isCoCartesianEdge_moduleOneTransport φ) (moduleOneBaseChange φ) (moduleOneBaseChange_ι φ) he₁
    (SSet.yonedaEquiv.injective (Subtype.ext ?_)) ε (Subtype.ext (hε.trans rfl))
  refine hx.trans ?_
  refine Eq.trans ?_ (congrArg SSet.yonedaEquiv (show (lift (SSet.const A) (𝟙 Δ[1]) ≫
      moduleOneTransport φ) ≫ (InfinityCat.fibre (moduleFamilyToNFin k) (NFin.pt.{u + 1} 1)).ι =
    lift (SSet.const (moduleFibreVertex R M)) (𝟙 Δ[1]) ≫ baseChangeTransport φ by
      rw [Category.assoc, moduleOneTransport_ι, ← Category.assoc, lift_whiskerRight, const_comp]
      exact congrArg (fun z => lift (SSet.const z) (𝟙 Δ[1]) ≫ baseChangeTransport φ)
        (Iso.hom_inv_id_app_apply (moduleOneFibreIso R) _ _))).symm
  exact (yonedaEquiv_baseChangeTransport φ M).symm.trans rfl

end DerivedGeometry
