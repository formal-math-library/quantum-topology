import Canon.Lemmas.DerivedGeometry.DG.ModuleFamilyBaseChange
import Canon.Lemmas.DerivedGeometry.DGModule.BaseChangeFunctor
import Canon.Lemmas.DerivedGeometry.DGModule.ModuleNerve
import Canon.Lemmas.InfinityCat.CoherentAdjunction
import Canon.Lemmas.InfinityCat.CoherentVertices

/-!
# Base change as a transport in the family of modules

The fibre of the family of modules over an algebra `R` and one position is the coherent nerve of
the semifree modules over `R`.  Along `φ : R → S` the maps `m ↦ 1 ⊗ m` give a transport of this
fibre with coCartesian edges, whose end is the base change of modules.

## Main definitions and results

* `DerivedGeometry.semifreeFibreIso R`: the fibre as a coherent nerve;
* `DerivedGeometry.baseChangeTransport φ`, with `baseChangeTransport_comp_proj`,
  `ι₀_comp_baseChangeTransport`, `isCoCartesianEdge_baseChangeTransport`;
* `DerivedGeometry.fibreBaseChange φ`: the end of the transport.
-/

universe u

open CategoryTheory Opposite Simplicial SimplicialCategory SSet MonoidalCategory
  CartesianMonoidalCategory InfinityCat

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [CommRing k]

/-- An algebra with one position, as a point of the base of the family of modules. -/
abbrev modulePoint (R : {R : CommDGAlgCat.{u} k // IsSemifree R}) :
    (DGAlgebra k ⊗ NFin.{u + 1} : SSet.{u + 1}) _⦋0⦌ :=
  (algebraVertex R, NFin.pt 1)

variable (R : {R : CommDGAlgCat.{u} k // IsSemifree R})

/-- The coherent nerve of the modules over `R` lies over the point of `R`. -/
theorem moduleNerveMap_comp_proj :
    moduleNerveMap R ≫ moduleFamilyProj k = SSet.const (modulePoint R) := by
  ext d T
  · exact (mem_ofSimplex_vertex_iff _ _).1 (moduleNerveMap_mem R T).1
  · obtain ⟨h₁, h₂⟩ := moduleNerveMap_mem R T
    exact (mem_ofSimplex_vertex_iff _ _).1 h₂

/-- The coherent nerve of the modules over `R`, as a map to the fibre of the family. -/
def toModuleFibre : SimplicialNerve (semifreeModules R).Obj ⟶
    (fibre (moduleFamilyProj k) (modulePoint R) : SSet.{u + 1}) :=
  SSet.Subcomplex.lift (moduleNerveMap R) (range_le_fibre _ _ _ (moduleNerveMap_comp_proj R))

instance : IsIso (toModuleFibre R) := by
  have : ∀ d, IsIso ((toModuleFibre R).app d) := fun d => by
    rw [isIso_iff_bijective]
    refine ⟨fun T T' h => moduleNerveMap_injective R d (congrArg Subtype.val h), fun x => ?_⟩
    have hx : (moduleFamilyProj k).app d x.1 =
        (DGAlgebra k ⊗ NFin.{u + 1} : SSet.{u + 1}).map (d.unop.const ⦋0⦌ 0).op (modulePoint R) :=
      (mem_ofSimplex_vertex_iff (X := DGAlgebra k ⊗ NFin.{u + 1}) _ _).1 x.2
    obtain ⟨T, hT⟩ := exists_of_mem_moduleCategory R
      ⟨⟨x.1, (mem_ofSimplex_vertex_iff _ _).2 (congrArg Prod.fst hx)⟩,
        (mem_ofSimplex_vertex_iff _ _).2 (congrArg Prod.snd hx)⟩
    exact ⟨T, Subtype.ext hT⟩
  exact NatIso.isIso_of_isIso_app _

/-- The fibre of the family over `R` is the coherent nerve of the modules over it. -/
def semifreeFibreIso : SimplicialNerve (semifreeModules R).Obj ≅
    (fibre (moduleFamilyProj k) (modulePoint R) : SSet.{u + 1}) :=
  asIso (toModuleFibre R)

theorem semifreeFibreIso_hom_ι :
    (semifreeFibreIso R).hom ≫ (fibre (moduleFamilyProj k) (modulePoint R)).ι = moduleNerveMap R :=
  rfl

variable {R} {S : {R : CommDGAlgCat.{u} k // IsSemifree R}} (φ : R.1 ⟶ S.1)

/-- The homotopy from the modules over `R` to their base changes. -/
abbrev baseChangeHomotopy :
    SimplicialNerve (semifreeModules R).Obj ⊗ Δ[1] ⟶ moduleFamily k :=
  CoherentNerve.transformation _ (isNatural_baseChangeHom φ)

/-- The values of the homotopy keep the position. -/
theorem indexHom_endApp_baseChange {M N : (semifreeModules R).Obj} (s t : Fin 2) (h : s ≤ t)
    (x : (sHom M N).obj (op ⦋0⦌)) :
    ∀ (hs : (moduleTuplesToFinPtd k).obj (CoherentNerve.endValue (semifreeModulesIncl R)
        ((moduleBaseChange φ).comp SSet (semifreeModulesIncl S)) s M) = FinPtd.of.{u + 1} 1)
      (ht : FinPtd.of.{u + 1} 1 = (moduleTuplesToFinPtd k).obj (CoherentNerve.endValue
        (semifreeModulesIncl R) ((moduleBaseChange φ).comp SSet (semifreeModulesIncl S)) t N)),
      (moduleTuplesToFinPtd k).map ((homEquiv' _ _).symm (CoherentNerve.endApp
          (F₀ := semifreeModulesIncl R)
          (F₁ := (moduleBaseChange φ).comp SSet (semifreeModulesIncl S))
          (fun M => baseChangeHom φ 1 fun _ => (show SemifreeModule R.1.obj from M)) s t h x)) =
        eqToHom hs ≫ 𝟙 (FinPtd.of.{u + 1} 1) ≫ eqToHom ht := by
  fin_cases s <;> fin_cases t
  · intro hs ht
    refine Eq.trans ?_ ((Category.id_comp _).trans (Category.id_comp _)).symm
    exact (x.2 (op ⦋0⦌) _).2
  · intro hs ht
    refine Eq.trans ?_ ((Category.id_comp _).trans (Category.id_comp _)).symm
    exact (congrArg (· ≫ 𝟙 (FinPtd.of.{u} 1)) (x.2 (op ⦋0⦌) _).2).trans (Category.id_comp _)
  · exact absurd h (by decide)
  · intro hs ht
    refine Eq.trans ?_ ((Category.id_comp _).trans (Category.id_comp _)).symm
    exact (((moduleBaseChange φ).map M N).app _ x).2 (op ⦋0⦌) _ |>.2

/-- The homotopy lies over one position. -/
theorem baseChangeHomotopy_comp_toNFin :
    baseChangeHomotopy φ ≫ moduleFamilyToNFin k = SSet.const (NFin.pt 1) := by
  ext d q
  let τ := stdSimplex.asOrderHom q.2
  have hobj : ∀ (s : Fin 2) (X : (semifreeModules R).Obj),
      (moduleTuplesToFinPtd k).obj (CoherentNerve.endValue (semifreeModulesIncl R)
        ((moduleBaseChange φ).comp SSet (semifreeModulesIncl S)) s X) = FinPtd.of.{u + 1} 1 := by
    intro s X
    fin_cases s <;> rfl
  refine CategoryTheory.Functor.ext (fun a => hobj _ _) fun a b f => ?_
  change (moduleTuplesToFinPtd k).map ((CoherentNerve.underlying
    (show EnrichedFunctor SSet.{u} (SimplicialThickening (ULift.{u} (Fin (d.unop.len + 1))))
      (moduleTuples k).Obj from (baseChangeHomotopy φ).app d q)).map
    (CoherentNerve.edgePath _ _
      (show ULift.up.{u} a ≤ ULift.up b from ULift.up_le.mpr (leOfHom f)))) = _
  rw [CoherentNerve.underlying_map]
  exact indexHom_endApp_baseChange φ (τ a) (τ b) (τ.monotone (leOfHom f)) _ (hobj _ _)
    (hobj _ _).symm

/-- The homotopy lies over `φ`. -/
theorem baseChangeHomotopy_comp_toAlgebra :
    baseChangeHomotopy φ ≫ moduleFamilyToAlgebra k =
      snd _ _ ≫ SSet.yonedaEquiv.symm (algebraEdge φ).edge := by
  ext d q
  let τ := stdSimplex.asOrderHom q.2
  let x : ComposableArrows (semifreeAlgebras k).Obj 1 := ComposableArrows.mk₁ (algebraMapHom φ)
  have hobj : ∀ (s : Fin 2) (X : (semifreeModules R).Obj),
      (moduleTuplesToAlgebras k).obj (CoherentNerve.endValue (semifreeModulesIncl R)
        ((moduleBaseChange φ).comp SSet (semifreeModulesIncl S)) s X) = x.obj s := by
    intro s X
    fin_cases s <;> rfl
  refine CoherentNerve.functor_ext_values (fun a => hobj _ _) fun a b e c => ?_
  have key : ∀ (s t : Fin 2) (h : s ≤ t) {M N : (semifreeModules R).Obj}
      (z : (sHom M N).obj e) (hs ht),
      CoherentNerve.sCast (C := (semifreeAlgebras k).Obj) hs ht
        (((moduleTuplesToAlgebras k).map _ _).app e (CoherentNerve.endApp
          (F₀ := semifreeModulesIncl R)
          (F₁ := (moduleBaseChange φ).comp SSet (semifreeModulesIncl S))
          (fun M => baseChangeHom φ 1 fun _ => (show SemifreeModule R.1.obj from M)) s t h z)) =
        CoherentNerve.constSimplex (x.map (homOfLE h)) e := by
    intro s t h M N z
    fin_cases s <;> fin_cases t
    · intro hs ht
      exact Subtype.ext (Functor.functorHom_ext fun m θ => (z.2 m θ).1)
    · intro hs ht
      exact Subtype.ext (Functor.functorHom_ext fun m θ =>
        (congrArg (· ≫ formsMap φ m) (z.2 m θ).1).trans (Category.id_comp _))
    · exact absurd h (by decide)
    · intro hs ht
      exact Subtype.ext (Functor.functorHom_ext fun m θ =>
        ((((moduleBaseChange φ).map M N).app e z).2 m θ).1)
  refine (key (τ a.down) (τ b.down) (τ.monotone (CoherentNerve.Chains.le_of_chain c : a ≤ b))
    (((show EnrichedFunctor SSet.{u} (SimplicialThickening (ULift.{u} (Fin (d.unop.len + 1))))
      (semifreeModules R).Obj from q.1).map ⟨a⟩ ⟨b⟩).app e c) (hobj _ _) (hobj _ _)).trans ?_
  rfl

/-- The transport of modules along base change, on the fibre. -/
def baseChangeTransport :
    (fibre (moduleFamilyProj k) (modulePoint R) : SSet.{u + 1}) ⊗ Δ[1] ⟶ moduleFamily k :=
  (semifreeFibreIso R).inv ▷ Δ[1] ≫ baseChangeHomotopy φ

/-- Base change of the fibres: the end of the transport. -/
def fibreBaseChange : (fibre (moduleFamilyProj k) (modulePoint R) : SSet.{u + 1}) ⟶
    (fibre (moduleFamilyProj k) (modulePoint S) : SSet.{u + 1}) :=
  (semifreeFibreIso R).inv ≫ CoherentNerve.mapOfEnriched (moduleBaseChange φ) ≫
    (semifreeFibreIso S).hom

theorem semifreeFibreIso_hom_comp_fibreBaseChange :
    (semifreeFibreIso R).hom ≫ fibreBaseChange φ =
      CoherentNerve.mapOfEnriched (moduleBaseChange φ) ≫ (semifreeFibreIso S).hom :=
  Iso.hom_inv_id_assoc _ _

/-- The transport lies over `φ` and one position. -/
theorem baseChangeTransport_comp_proj :
    baseChangeTransport φ ≫ moduleFamilyProj k =
      snd _ _ ≫ lift (SSet.yonedaEquiv.symm (algebraEdge φ).edge) (SSet.const (NFin.pt 1)) := by
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
  · simp only [moduleFamilyProj, baseChangeTransport, Category.assoc, lift_fst,
      baseChangeHomotopy_comp_toAlgebra, whiskerRight_snd_assoc]
  · simp only [moduleFamilyProj, baseChangeTransport, Category.assoc, lift_snd,
      baseChangeHomotopy_comp_toNFin, comp_const]

/-- The transport starts at the inclusion. -/
theorem ι₀_comp_baseChangeTransport :
    ι₀ ≫ baseChangeTransport φ = (fibre (moduleFamilyProj k) (modulePoint R)).ι := by
  rw [baseChangeTransport, ι₀_comp_assoc]
  refine (congrArg ((semifreeFibreIso R).inv ≫ ·)
    (CoherentNerve.ι₀_comp_transformation _ (isNatural_baseChangeHom φ))).trans ?_
  exact (Iso.inv_comp_eq _).2 (semifreeFibreIso_hom_ι R).symm

/-- The transport ends at base change. -/
theorem fibreBaseChange_ι :
    fibreBaseChange φ ≫ (fibre (moduleFamilyProj k) (modulePoint S)).ι =
      ι₁ ≫ baseChangeTransport φ := by
  rw [baseChangeTransport, ι₁_comp_assoc, fibreBaseChange, Category.assoc, Category.assoc,
    semifreeFibreIso_hom_ι]
  exact congrArg ((semifreeFibreIso R).inv ≫ ·)
    ((CoherentNerve.mapOfEnriched_comp (moduleBaseChange φ) (semifreeModulesIncl S)).symm.trans
      (CoherentNerve.ι₁_comp_transformation _ (isNatural_baseChangeHom φ)).symm)

/-- The components of the transport are coCartesian. -/
theorem isCoCartesianEdge_baseChangeTransport [Algebra ℚ k]
    (x : (fibre (moduleFamilyProj k) (modulePoint R) : SSet.{u + 1}) _⦋0⦌) :
    IsCoCartesianEdge (moduleFamilyProj k)
      (SSet.yonedaEquiv (lift (SSet.const x) (𝟙 Δ[1]) ≫ baseChangeTransport φ)) := by
  let T : EnrichedFunctor SSet.{u} (SimplicialThickening (ULift.{u} (Fin 1)))
    (semifreeModules R).Obj := (semifreeFibreIso R).inv.app _ x
  have e : SSet.yonedaEquiv (lift (SSet.const x) (𝟙 Δ[1]) ≫ baseChangeTransport φ) =
      baseChangeEdge φ 1 fun _ => (show SemifreeModule R.1.obj from T.obj ⟨⟨0⟩⟩) := by
    refine Eq.trans ?_ (CoherentNerve.transformation_app_edge _ (isNatural_baseChangeHom φ) T)
    rw [yonedaEquiv_comp, yonedaEquiv_lift_const_id]
    change (baseChangeHomotopy φ).app _ ((semifreeFibreIso R).inv.app _
      ((fibre (moduleFamilyProj k) (modulePoint R) : SSet.{u + 1}).σ 0 x),
        stdSimplex.objMk₁ 1) = _
    rw [SSet.σ_naturality_apply]
    rfl
  rw [e]
  exact isCoCartesianEdge_baseChangeEdge_proj φ 1 _

end DerivedGeometry
