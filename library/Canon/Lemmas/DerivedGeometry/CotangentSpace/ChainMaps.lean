import Canon.Lemmas.InfinityCat.BaseChange
import Canon.Lemmas.InfinityCat.DerivedCategory.HomotopyCategory
import Canon.Lemmas.InfinityCat.DifferentialGradedNerve.Quasicategory
import Canon.Lemmas.LanglandsSpectral.LS.Bridge.ShiftComponents

/-!
# Chain maps of the maps from a complex to simplicial modules

A map from a complex to a simplicial module is a chain map to its normalised chains. Homotopic
chain maps lie in one component, and transport along an arrow of simplicial modules composes with
its normalised chains, up to homotopy.

## Main definitions and results

* `DerivedGeometry.IsChainMapOf`, with `DerivedGeometry.exists_isChainMapOf` and
  `DerivedGeometry.exists_point_isChainMapOf`: the correspondence.
* `DerivedGeometry.IsChainMapOf.nonempty_homotopy`: transports.
* `DerivedGeometry.IsChainMapOf.π₀_mk_eq`: components.
-/

universe u

open CategoryTheory Limits Simplicial Opposite SSet InfinityCat InfinityCat.DGNerve
  EnrichedDGCategory LanglandsSpectral

noncomputable section

namespace InfinityCat.DGNerve

/-- The chain maps of a triangle compose up to homotopy. -/
theorem nonempty_homotopy_of_triangle {A : Type (u + 1)} [Category.{u} A] [Abelian A]
    {a b c : ChainComplex A ℤ} {φ : reindexUp A a ⟶ reindexUp A b}
    {ψ : reindexUp A b ⟶ reindexUp A c} {χ : reindexUp A a ⟶ reindexUp A c}
    (t : Simplex ℤ (ChainComplex A ℤ) 2)
    (h₂ : (dgNerve ℤ (ChainComplex A ℤ)).δ 2 t = chainEdge φ)
    (h₀ : (dgNerve ℤ (ChainComplex A ℤ)).δ 0 t = chainEdge ψ)
    (h₁ : (dgNerve ℤ (ChainComplex A ℤ)).δ 1 t = chainEdge χ) :
    Nonempty (_root_.Homotopy (φ ≫ ψ) χ) := by
  let P : dgNerve ℤ (ChainComplex A ℤ) ⟶ nerve (HomotopyCategory A (ComplexShape.up ℤ)) :=
    dgNerveToHomotopyCategory ℤ (ChainComplex A ℤ) ≫ nerveMap (DerivedHo.cyclesClassToHomotopy A)
  have hP : ∀ {a b : ChainComplex A ℤ} (φ : reindexUp A a ⟶ reindexUp A b),
      P.app (op ⦋1⦌) (chainEdge φ) =
        ComposableArrows.mk₁ ((HomotopyCategory.quotient _ _).map φ) := fun φ =>
    ComposableArrows.ext₁ rfl rfl ((congrArg (HomotopyCategory.quotient _ _).map
      (CochainComplex.HomComplex.Cocycle.homOf_ofHom_eq_self φ)).trans
        ((Category.id_comp _).trans (Category.comp_id _)).symm)
  exact ⟨HomotopyCategory.homotopyOfEq _ _ ((Functor.map_comp _ _ _).trans
    ((nerve.nonempty_compStruct_iff _ _ _).1 ⟨Edge.CompStruct.mk (P.app _ t)
      ((δ_naturality_apply P 2 t).symm.trans ((congrArg _ h₂).trans (hP φ)))
      ((δ_naturality_apply P 0 t).symm.trans ((congrArg _ h₀).trans (hP ψ)))
      ((δ_naturality_apply P 1 t).symm.trans ((congrArg _ h₁).trans (hP χ)))⟩))⟩

end InfinityCat.DGNerve

namespace DerivedGeometry

variable {k : Type u} [CommRing k] {K : CommAlgCat.{u} k} {L : ChainComplex (ModuleCat.{u} K) ℤ}
  {M M' : SimplicialObject (ModuleCat.{u} K)}

variable (L) in
/-- The maps out of a complex, over simplicial modules. -/
abbrev mapsFromOver : Over (nerve (SimplicialObject (ModuleCat.{u} K)) : SSet.{u + 1}) :=
  Over.mk (mapsFrom.proj L)

variable (L) in
/-- They form a left fibration. -/
theorem leftFibrations_mapsFromOver : leftFibrations (mapsFromOver L).hom :=
  MorphismProperty.pullback_snd (P := SSet.leftHornInclusions.rlp) _ _
    (underVertex.leftFibrations_forget (complexVertex L))

/-- The map `a` from `L` to the simplicial module `M` is the chain map `φ` to the normalised chains
of `M`. -/
def IsChainMapOf (a : (objectFibre (mapsFromOver L) M) _⦋0⦌)
    (φ : reindexUp _ L ⟶ reindexUp _ ((normalisedChains K).obj M)) : Prop :=
  ((pullback.fst _ _ : mapsFrom L ⟶ _).app _
    ((pullback.fst _ _ : _ ⟶ (mapsFromOver L).left).app _ a)).1 = chainEdge φ

/-- The simplices of the maps out of a complex end at normalised chains. -/
theorem mapsFrom_condition_apply {n : SimplexCategoryᵒᵖ} (x : (mapsFrom L).obj n) :
    (underVertex.forget (complexVertex L)).app _ ((pullback.fst _ _ : mapsFrom L ⟶ _).app _ x) =
      (simplicialModulesToComplexes K).app _ ((mapsFrom.proj L).app _ x) :=
  ConcreteCategory.congr_hom (NatTrans.congr_app
    (pullback.condition (f := underVertex.forget (complexVertex L))
      (g := simplicialModulesToComplexes K)) n) x

/-- The normalised chains of a simplicial module, as a vertex. -/
theorem simplicialModulesToComplexes_objectVertex :
    (simplicialModulesToComplexes K).app _ (objectVertex M) =
      complexVertex ((normalisedChains K).obj M) :=
  congrArg ((nerveToDGNerve ℤ (ChainComplex (ModuleCat.{u} K) ℤ)).app _)
    (ComposableArrows.ext₀ (G := ComposableArrows.mk₀
      ((chainMapCycles (ModuleCat.{u} K)).obj ((normalisedChains K).obj M))) rfl)

/-- The normalised chains of a map of simplicial modules, as an edge. -/
theorem simplicialModulesToComplexes_edgeMk (f : M ⟶ M') :
    (simplicialModulesToComplexes K).app _ (nerve.edgeMk f).edge =
      chainEdge ((ChainComplex.cochainComplexEquivalence _).functor.map
        ((normalisedChains K).map f)) :=
  DerivedRectification.simplex_one_ext (funext fun i => match i with
    | 0 => rfl
    | 1 => rfl) HEq.rfl

/-- Every map from the complex to a simplicial module is a chain map. -/
theorem exists_isChainMapOf (a : (objectFibre (mapsFromOver L) M) _⦋0⦌) :
    ∃ φ, IsChainMapOf a φ := by
  let x := (pullback.fst _ _ : mapsFrom L ⟶ _).app _
    ((pullback.fst _ _ : _ ⟶ (mapsFromOver L).left).app _ a)
  have h := (underVertex.forget_app_eq_δ x).symm.trans
    ((mapsFrom_condition_apply _).trans (congrArg _ (hom_app_fst (W := mapsFromOver L) a)))
  exact exists_eq_chainEdge x.1 (congrArg (fun y : Simplex ℤ _ 0 => y.obj 0) x.2)
    (congrArg (fun y : Simplex ℤ _ 0 => y.obj 0) h)

/-- Every chain map to normalised chains is a map to the simplicial module. -/
theorem exists_point_isChainMapOf
    (φ : reindexUp _ L ⟶ reindexUp _ ((normalisedChains K).obj M)) :
    ∃ a : (objectFibre (mapsFromOver L) M) _⦋0⦌, IsChainMapOf a φ := by
  let x : (underVertex (complexVertex L)) _⦋0⦌ :=
    ⟨chainEdge φ, DerivedRectification.simplex_zero_ext (funext fun _ => rfl)⟩
  obtain ⟨z, hz, hz'⟩ := exists_app_of_isPullback (IsPullback.of_hasPullback
    (underVertex.forget (complexVertex L)) (simplicialModulesToComplexes K)) x (objectVertex M) (by
      rw [simplicialModulesToComplexes_objectVertex]
      exact (underVertex.forget_app_eq_δ x).trans
        (DerivedRectification.simplex_zero_ext (funext fun i => match i with | 0 => rfl)))
  obtain ⟨a, rfl⟩ := exists_fibre_point (W := mapsFromOver L) z hz'
  exact ⟨a, congrArg Subtype.val hz⟩

/-- **Transport composes with normalised chains, up to homotopy.** -/
theorem IsChainMapOf.nonempty_homotopy {a : (objectFibre (mapsFromOver L) M) _⦋0⦌}
    {b : (objectFibre (mapsFromOver L) M') _⦋0⦌}
    {φ : reindexUp _ L ⟶ reindexUp _ ((normalisedChains K).obj M)} (ha : IsChainMapOf a φ)
    {ψ : reindexUp _ L ⟶ reindexUp _ ((normalisedChains K).obj M')} (hb : IsChainMapOf b ψ)
    {f : M ⟶ M'} (h : Transports (W := mapsFromOver L) (arrowClass f) a b) :
    Nonempty (_root_.Homotopy (φ ≫ (ChainComplex.cochainComplexEquivalence _).functor.map
      ((normalisedChains K).map f)) ψ) := by
  obtain ⟨ε, e, he, hf⟩ := h
  obtain rfl := edge_eq_edgeMk_of_edgeClass_eq hf
  let t := (pullback.fst _ _ : mapsFrom L ⟶ _).app _ ε.edge
  refine nonempty_homotopy_of_triangle t.1 ?_ ?_ ?_
  · refine (underVertex.δ_val 1 t).symm.trans (Eq.trans ?_ ha)
    exact congrArg Subtype.val ((δ_naturality_apply _ _ _).symm.trans (congrArg _ ε.src_eq))
  · exact (underVertex.forget_app_eq_δ t).symm.trans ((mapsFrom_condition_apply _).trans
      ((congrArg _ he).trans (simplicialModulesToComplexes_edgeMk f)))
  · refine (underVertex.δ_val 0 t).symm.trans (Eq.trans ?_ hb)
    exact congrArg Subtype.val ((δ_naturality_apply _ _ _).symm.trans (congrArg _ ε.tgt_eq))

/-- **Homotopic chain maps lie in one component.** -/
theorem IsChainMapOf.π₀_mk_eq {a b : (objectFibre (mapsFromOver L) M) _⦋0⦌}
    {φ ψ : reindexUp _ L ⟶ reindexUp _ ((normalisedChains K).obj M)} (ha : IsChainMapOf a φ)
    (hb : IsChainMapOf b ψ) (H : _root_.Homotopy φ ψ) : π₀.mk a = π₀.mk b := by
  obtain ⟨t, h₂, h₀, h₁, ht⟩ := exists_triangle_of_homotopy H
  let x : (underVertex (complexVertex L)) _⦋1⦌ :=
    ⟨t, DerivedRectification.simplex_zero_ext (funext fun _ => congrFun ht 0)⟩
  let sq := IsPullback.of_hasPullback (underVertex.forget (complexVertex L))
    (simplicialModulesToComplexes K)
  obtain ⟨z, hz, hz'⟩ := exists_app_of_isPullback sq x (Edge.id (objectVertex M)).edge (by
    rw [Edge.id_edge, SSet.σ_naturality_apply, simplicialModulesToComplexes_objectVertex]
    exact (underVertex.forget_app_eq_δ x).trans (h₀.trans
      (σ_zero_eq_chainEdge (complexVertex ((normalisedChains K).obj M))).symm))
  have hend : ∀ (i : Fin 2) {a : (objectFibre (mapsFromOver L) M) _⦋0⦌}
      {φ : reindexUp _ L ⟶ reindexUp _ ((normalisedChains K).obj M)}, IsChainMapOf a φ →
      (dgNerve ℤ (ChainComplex (ModuleCat.{u} K) ℤ)).δ i.succ t = chainEdge φ →
      (mapsFrom L).δ i z = (pullback.fst _ _ : _ ⟶ (mapsFromOver L).left).app _ a := by
    intro i a φ ha hi
    refine app_ext_of_isPullback sq (Subtype.ext ?_) ?_
    · rw [SSet.δ_naturality_apply, hz, underVertex.δ_val]
      exact hi.trans ha.symm
    · rw [SSet.δ_naturality_apply, hz']
      exact (match i with
        | 0 => (Edge.id (objectVertex M)).tgt_eq
        | 1 => (Edge.id (objectVertex M)).src_eq : _ = objectVertex M).trans
          (hom_app_fst (W := mapsFromOver L) a).symm
  exact (transports_id_iff (leftFibrations_mapsFromOver L)).1
    ⟨Edge.mk z (hend 1 ha h₂) (hend 0 hb h₁), Edge.id _, hz', Truncated.HomotopyCategory.homMk_id _⟩

end DerivedGeometry

end
