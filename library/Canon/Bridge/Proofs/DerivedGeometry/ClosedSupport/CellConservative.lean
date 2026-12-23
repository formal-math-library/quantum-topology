import Canon.Bridge.Proofs.DerivedGeometry.ModuleZero
import Canon.Lemmas.DerivedGeometry.BaseChange.ModuleTransport
import Canon.Lemmas.DerivedGeometry.ClosedSupport.OpenTestPoint
import Canon.Lemmas.DerivedGeometry.ClosedSupport.TorsionCone
import Canon.Lemmas.DerivedGeometry.DG.ModuleFamilyBaseChange
import Canon.Lemmas.DerivedGeometry.DG.ModuleTransports
import Canon.Lemmas.DerivedGeometry.IndProper.ValueTransport
import Canon.Lemmas.DerivedGeometry.FlatDescent.CoCartesianEdges
import Canon.Lemmas.InfinityCat.AssociatedInvertible
import Canon.Lemmas.InfinityCat.AssociatedValue
import Canon.Lemmas.InfinityCat.Straightening.Edges

/-!
# Acyclicity and torsion in the family of modules

In the fibres of the modules over semifree algebras the zero objects are the acyclic modules, and
a transport along a map of algebras is, up to isomorphism, base change along it.

* `DerivedGeometry.isZeroVertex_moduleOne_iff`: zero objects are acyclic.
* `DerivedGeometry.isZeroVertex_transport_iff`: the zero test for transports.
* `DerivedGeometry.isInvertibleEdge_of_transport_koszulIncl`: transport to a Koszul algebra
  detects the invertible maps of torsion modules.
-/

universe u

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory SSet InfinityCat

attribute [local instance 2000] Preorder.smallCategory

namespace DerivedGeometry

variable {k : Type u} [Field k] [CharZero k] {R S : {R : CommDGAlgCat.{u} k // IsSemifree R}}

/-- **The zero objects of a fibre are the acyclic modules.** -/
theorem isZeroVertex_moduleOne_iff
    (x : (InfinityCat.fibre (moduleOneProj k) (algebraVertex R) : SSet.{u + 1}) _⦋0⦌) :
    IsZeroVertex (InfinityCat.fibre (moduleOneProj k) (algebraVertex R) : SSet.{u + 1}) x ↔
      (fibreModule x).toDGModule.IsAcyclic := by
  refine Iff.trans ⟨isZeroVertex_app_iso (moduleFibreIso (algebraVertex R)), fun h => ?_⟩
    (isZeroVertex_moduleCategory_iff _)
  have := isZeroVertex_app_iso (moduleFibreIso (algebraVertex R)).symm h
  rwa [Iso.symm_hom, Iso.hom_inv_id_app_apply] at this

/-- **A transport of a module is zero exactly when its base change is acyclic.** -/
theorem isZeroVertex_transport_iff {φ : R.1 ⟶ S.1}
    {f : SSet.Edge (algebraVertex R) (algebraVertex S)} (hf : f.edge = (algebraEdge φ).edge)
    {F : (InfinityCat.fibre (moduleOneProj k) (algebraVertex R) : SSet.{u + 1}) ⟶
      InfinityCat.fibre (moduleOneProj k) (algebraVertex S)}
    (hF : IsAssociatedFunctor (moduleOneProj k) f F)
    (x : (InfinityCat.fibre (moduleOneProj k) (algebraVertex R) : SSet.{u + 1}) _⦋0⦌) :
    IsZeroVertex (InfinityCat.fibre (moduleOneProj k) (algebraVertex S) : SSet.{u + 1})
        (F.app _ x) ↔
      ((fibreModule x).baseChange φ.hom).toDGModule.IsAcyclic := by
  obtain ⟨i⟩ := nonempty_hoObj_iso_transport hf hF x
  have : Quasicategory (InfinityCat.fibre (moduleOneProj k) (algebraVertex S) : SSet.{u + 1}) :=
    @quasicategory_of_iso _ _ (moduleFibreIso _).symm (quasicategory_moduleCategory S)
  refine Iff.trans ⟨isZeroVertex_of_iso i, isZeroVertex_of_iso i.symm⟩ ?_
  rw [isZeroVertex_moduleOne_iff, fibreModule_fibreObject]

/-- An edge of a fibre is that of a chain map, and is invertible exactly when this is a
quasi-isomorphism. -/
theorem exists_hom_of_edge
    {x y : (InfinityCat.fibre (moduleOneProj k) (algebraVertex R) : SSet.{u + 1}) _⦋0⦌}
    (L : SSet.Edge x y) :
    ∃ g : (fibreModule x).toDGModule ⟶ (fibreModule y).toDGModule,
      L.edge.1.1 = SemifreePair.edge (SemifreePair.ofHom g) ∧
        ((InfinityCat.fibre (moduleOneProj k) (algebraVertex R) : SSet.{u + 1}).IsInvertibleEdge
            L.edge ↔ DGModule.quasiIsomorphisms R.1.obj g) := by
  obtain ⟨M, rfl⟩ : ∃ M, x = fibreObject M := by
    obtain ⟨M, hM⟩ := exists_eq_moduleObject ((moduleFibreIso (algebraVertex R)).hom.app _ x)
    exact ⟨M, by rw [fibreObject, ← hM, Iso.hom_inv_id_app_apply]⟩
  obtain ⟨N, rfl⟩ : ∃ N, y = fibreObject N := by
    obtain ⟨N, hN⟩ := exists_eq_moduleObject ((moduleFibreIso (algebraVertex R)).hom.app _ y)
    exact ⟨N, by rw [fibreObject, ← hN, Iso.hom_inv_id_app_apply]⟩
  rw [fibreModule_fibreObject, fibreModule_fibreObject]
  let L' : SSet.Edge (moduleObject R M) (moduleObject R N) :=
    SSet.Edge.mk ((moduleFibreIso (algebraVertex R)).hom.app _ L.edge)
      ((L.map (moduleFibreIso (algebraVertex R)).hom).src_eq.trans
        (Iso.inv_hom_id_app_apply _ _ _))
      ((L.map (moduleFibreIso (algebraVertex R)).hom).tgt_eq.trans
        (Iso.inv_hom_id_app_apply _ _ _))
  obtain ⟨c, hc⟩ := exists_chainMapEdge_eq L'
  obtain ⟨g, rfl⟩ := exists_homCycleOfHom_eq c
  refine ⟨g, ?_, ?_⟩
  · rw [SemifreePair.edge_ofHom, ← hc]
    rfl
  · refine Iff.trans ⟨fun h => LocalizationExistence.isInvertibleEdge_app
      (moduleFibreIso (algebraVertex R)).hom h, fun h => ?_⟩ (show
        (moduleCategory R).IsInvertibleEdge L'.edge ↔ DGModule.quasiIsomorphisms R.1.obj g from ?_)
    · have := LocalizationExistence.isInvertibleEdge_app
        (moduleFibreIso (algebraVertex R)).inv h
      rwa [Iso.hom_inv_id_app_apply] at this
    · rw [hc]
      refine ⟨SemifreePair.quasiIsomorphisms_of_isInvertibleEdge, fun hg => ?_⟩
      obtain ⟨I⟩ := (invertsEdge_moduleHom (M := (M : (semifreeModules R).Obj))
        (N := (N : (semifreeModules R).Obj)) hg).nonempty_invStruct
      exact ⟨(I.map (toModuleCategory R)).ofEq (toModuleCategory_edge g)⟩

omit [CharZero k] in
/-- A triangle of the modules with degenerate first and last side over the pointed sets is one of
single modules. -/
theorem mem_singleModules_of_faces (t : (moduleFamily k) _⦋2⦌)
    (h₂ : (moduleFamily k).δ 2 t ∈
      (InfinityCat.fibre (moduleFamilyToNFin k) (NFin.pt.{u + 1} 1)).obj (op ⦋1⦌))
    (h₀ : (moduleFamily k).δ 0 t ∈
      (InfinityCat.fibre (moduleFamilyToNFin k) (NFin.pt.{u + 1} 1)).obj (op ⦋1⦌)) :
    t ∈ (InfinityCat.fibre (moduleFamilyToNFin k) (NFin.pt.{u + 1} 1)).obj (op ⦋2⦌) := by
  replace h₂ := (SSet.δ_naturality_apply (moduleFamilyToNFin k) 2 t).symm.trans
    ((mem_ofSimplex_vertex_iff _ _).1 h₂)
  replace h₀ := (SSet.δ_naturality_apply (moduleFamilyToNFin k) 0 t).symm.trans
    ((mem_ofSimplex_vertex_iff _ _).1 h₀)
  refine (mem_ofSimplex_vertex_iff _ _).2 ?_
  generalize (moduleFamilyToNFin k).app (op ⦋2⦌) t = T at h₂ h₀ ⊢
  obtain ⟨A, B, C, a, b, rfl⟩ := ComposableArrows.mk₂_surjective T
  replace h₂ := (nerve.δ₂_mk₂_eq a b).symm.trans h₂
  replace h₀ := (nerve.δ₀_mk₂_eq a b).symm.trans h₀
  obtain rfl : A = FinPtd.of.{u + 1} 1 := congrArg (fun G => ComposableArrows.left G) h₂
  obtain rfl : B = FinPtd.of.{u + 1} 1 := congrArg (fun G => ComposableArrows.right G) h₂
  obtain rfl : C = FinPtd.of.{u + 1} 1 := congrArg (fun G => ComposableArrows.right G) h₀
  have ha := Functor.congr_hom h₂ (homOfLE (show (0 : Fin 2) ≤ 1 from Fin.zero_le _))
  have hb := Functor.congr_hom h₀ (homOfLE (show (0 : Fin 2) ≤ 1 from Fin.zero_le _))
  exact ComposableArrows.ext₂ rfl rfl rfl ha hb

omit [CharZero k] in
/-- The extension of a semilinear map with the values of `m ↦ 1 ⊗ g m` is the base change of
`g`. -/
theorem quasiIsomorphisms_baseChangeHom_of_lift {M N : SemifreeModule R.1.obj}
    {φ ψ : R.1.obj ⟶ S.1.obj} (hψ : ψ = φ) (g : M.toDGModule ⟶ N.toDGModule)
    (F : M.toDGModule ⟶ (N.baseChange φ).toDGModule.restrictScalars ψ)
    (hF : ∀ i, F.toLinearMap (M.gen i).val = N.toBaseChange φ (g.toLinearMap (M.gen i).val))
    (h : DGModule.quasiIsomorphisms S.1.obj (DGModule.baseChangeLift ψ F)) :
    DGModule.quasiIsomorphisms S.1.obj (SemifreeModule.baseChangeHom φ g) := by
  subst hψ
  rwa [show SemifreeModule.baseChangeHom ψ g = DGModule.baseChangeLift ψ F from
    SemifreeModule.hom_ext _ fun i => (SemifreeModule.baseChangeHom_gen ψ g i).trans
      ((DGModule.baseChangeLift_gen ψ F i).trans (hF i)).symm]

/-- **An edge that a transport inverts has an invertible base change.** -/
theorem quasiIsomorphisms_baseChangeHom_of_transport {φ : R.1 ⟶ S.1}
    {f : SSet.Edge (algebraVertex R) (algebraVertex S)} (hf : f.edge = (algebraEdge φ).edge)
    {F : (InfinityCat.fibre (moduleOneProj k) (algebraVertex R) : SSet.{u + 1}) ⟶
      InfinityCat.fibre (moduleOneProj k) (algebraVertex S)}
    (hF : IsAssociatedFunctor (moduleOneProj k) f F)
    {x y : (InfinityCat.fibre (moduleOneProj k) (algebraVertex R) : SSet.{u + 1}) _⦋0⦌}
    {L : SSet.Edge x y} {g : (fibreModule x).toDGModule ⟶ (fibreModule y).toDGModule}
    (hg : L.edge.1.1 = SemifreePair.edge (SemifreePair.ofHom g))
    (hL : (InfinityCat.fibre (moduleOneProj k) (algebraVertex S) : SSet.{u + 1}).IsInvertibleEdge
      (L.map F).edge) :
    DGModule.quasiIsomorphisms S.1.obj (SemifreeModule.baseChangeHom φ.hom g) := by
  have := quasicategory_dgAlgebra k
  let Y := InfinityCat.fibre (moduleFamilyToNFin k) (NFin.pt.{u + 1} 1)
  have hY := (isCoCartesianFibration_moduleFamilyProj k).of_isPullback isPullback_moduleOneProj
  let M := fibreModule x
  let N := fibreModule y
  have hb : ∀ P : SemifreeModule R.1.obj,
      SemifreePair.edge (SemifreePair.toBaseChange φ P) ∈ Y.obj (op ⦋1⦌) := fun P => by
    rw [SemifreePair.edge_toBaseChange]
    exact (SSet.Subcomplex.mem_ofSimplex_obj_iff _ _).2
      ⟨SimplexCategory.σ 0, (congrArg Prod.snd (Prestack.moduleFamilyProj_baseChangeEdge φ P)).symm⟩
  have hbc : ∀ P : SemifreeModule R.1.obj,
      IsCoCartesianEdge (moduleOneProj k) (⟨_, hb P⟩ : (Y : SSet.{u + 1}) _⦋1⦌) ∧
        (moduleOneProj k).app _ (⟨_, hb P⟩ : (Y : SSet.{u + 1}) _⦋1⦌) = f.edge := fun P => by
    refine ⟨IsCoCartesianEdge.of_isPullback isPullback_moduleOneProj ?_, ?_⟩
    · show IsCoCartesianEdge _ (SemifreePair.edge (SemifreePair.toBaseChange φ P))
      rw [SemifreePair.edge_toBaseChange]
      exact isCoCartesianEdge_baseChangeEdge_proj φ 1 fun _ => P
    · show (moduleFamilyToAlgebra k).app _ (SemifreePair.edge (SemifreePair.toBaseChange φ P)) = _
      rw [SemifreePair.edge_toBaseChange]
      exact (congrArg Prod.fst (Prestack.moduleFamilyProj_baseChangeEdge φ P)).trans hf.symm
  obtain ⟨t, h₂, h₀, h₁⟩ := SemifreePair.exists_triangle (SemifreePair.ofHom g)
    (SemifreePair.toBaseChange φ N)
  have ht : t ∈ Y.obj (op ⦋2⦌) := mem_singleModules_of_faces t
    (by rw [h₂, ← hg]; exact L.edge.1.2) (by rw [h₀]; exact hb N)
  let T : (Y : SSet.{u + 1}) _⦋2⦌ := ⟨t, ht⟩
  have hT₂ : (Y : SSet.{u + 1}).δ 2 T = L.edge.1 := Subtype.ext (h₂.trans hg.symm)
  have hT₀ : (Y : SSet.{u + 1}).δ 0 T = ⟨_, hb N⟩ := Subtype.ext h₀
  have key := hF.isCoCartesianEdge_of_compStruct hY L hL
    (l := SSet.Edge.mk ((Y : SSet.{u + 1}).δ 2 T) rfl rfl)
    (e := SSet.Edge.mk ((Y : SSet.{u + 1}).δ 0 T)
      ((Y : SSet.{u + 1}).δ_comp_δ_apply (i := (0 : Fin 2)) (j := 1) (by decide) T).symm rfl)
    (g := SSet.Edge.mk ((Y : SSet.{u + 1}).δ 1 T)
      (show (Y : SSet.{u + 1}).δ 1 ((Y : SSet.{u + 1}).δ 1 T) =
          (Y : SSet.{u + 1}).δ 1 ((Y : SSet.{u + 1}).δ 2 T) from
        ((Y : SSet.{u + 1}).δ_comp_δ_self_apply (i := (1 : Fin 2)) T))
      (show (Y : SSet.{u + 1}).δ 0 ((Y : SSet.{u + 1}).δ 1 T) =
          (Y : SSet.{u + 1}).δ 0 ((Y : SSet.{u + 1}).δ 0 T) from
        ((Y : SSet.{u + 1}).δ_comp_δ_self_apply (i := (0 : Fin 2)) T).symm))
    hT₂ ((congrArg (IsCoCartesianEdge (moduleOneProj k)) hT₀).mpr (hbc N).1)
    ((congrArg ((moduleOneProj k).app _) hT₀).trans (hbc N).2)
    ⟨SSet.Edge.CompStruct.mk T rfl rfl rfl⟩
  have := (Straightening.isCoCartesianEdge_app_iff_of_isPullback
    (isCoCartesianFibration_moduleFamilyProj k) isPullback_moduleOneProj _).2 key
  change IsCoCartesianEdge (moduleFamilyProj k) ((moduleFamily k).δ 1 t) at this
  rw [h₁, SemifreePair.isCoCartesianEdge_edge_proj_iff] at this
  exact quasiIsomorphisms_baseChangeHom_of_lift (Category.id_comp φ.hom) g
    (DGModuleOver.Hom.map (SemifreePair.ofHom g ≫ SemifreePair.toBaseChange φ N))
    (fun i => rfl) this

/-- **Transport to a Koszul algebra detects the invertible maps of torsion modules.** -/
theorem isInvertibleEdge_of_transport_koszulIncl {r : ℕ} (c : Fin r → CommDGAlgCat.zeroCycles R.1)
    {f : SSet.Edge (algebraVertex R)
      (algebraVertex ⟨koszulAlgebra c, isSemifree_koszulAlgebra R.2 c⟩)}
    (hf : f.edge = (algebraEdge (R := R)
      (S := ⟨koszulAlgebra c, isSemifree_koszulAlgebra R.2 c⟩) (koszulIncl c)).edge)
    {F : (InfinityCat.fibre (moduleOneProj k) (algebraVertex R) : SSet.{u + 1}) ⟶
      InfinityCat.fibre (moduleOneProj k)
        (algebraVertex ⟨koszulAlgebra c, isSemifree_koszulAlgebra R.2 c⟩)}
    (hF : IsAssociatedFunctor (moduleOneProj k) f F)
    {x y : (InfinityCat.fibre (moduleOneProj k) (algebraVertex R) : SSet.{u + 1}) _⦋0⦌}
    (L : SSet.Edge x y)
    (hx : ∀ a, (fibreModule x).toDGModule.IsTorsionAt (c a).1)
    (hy : ∀ a, (fibreModule y).toDGModule.IsTorsionAt (c a).1)
    (hL : (InfinityCat.fibre (moduleOneProj k)
      (algebraVertex ⟨koszulAlgebra c, isSemifree_koszulAlgebra R.2 c⟩) :
        SSet.{u + 1}).IsInvertibleEdge (L.map F).edge) :
    (InfinityCat.fibre (moduleOneProj k) (algebraVertex R) : SSet.{u + 1}).IsInvertibleEdge
      L.edge := by
  obtain ⟨g, hg, hiff⟩ := exists_hom_of_edge L
  exact hiff.2 (quasiIsomorphisms_of_baseChangeHom_koszulIncl c g hx hy
    (quasiIsomorphisms_baseChangeHom_of_transport hf hF hg hL))

end DerivedGeometry
