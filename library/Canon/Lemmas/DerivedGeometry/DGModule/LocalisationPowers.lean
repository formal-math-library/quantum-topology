import Canon.DerivedGeometry.DG.Homology
import Canon.InfinityCat.Equivalence
import Canon.Lemmas.DerivedGeometry.DGModule.LocalisationHomotopy
import Canon.Lemmas.DerivedGeometry.DGModule.LocalisationTuples
import Canon.Lemmas.InfinityCat.CoherentInverse

/-!
# Path objects and quasi-isomorphisms of tuples of semifree modules

The tuple of path objects represents the simplices of maps into a tuple, its projections to the
vertices are quasi-isomorphisms, and the coherent nerve inverts every quasi-isomorphism of tuples.

## Main definitions and results

* `DerivedGeometry.pathTuple Y d`, `DerivedGeometry.pathEval Y d`: the power of a tuple.
* `DerivedGeometry.sComp_pathEval_bijective`: its universal property.
* `DerivedGeometry.operatorQuasiIsos R`: the quasi-isomorphisms in the simplicial category.
* `DerivedGeometry.isInvertibleEdge_operatorQuasiIsos`: the coherent nerve inverts them.
-/

universe u

open CategoryTheory Opposite Simplicial SimplicialCategory InfinityCat DerivedGeometry.Koszul

namespace DerivedGeometry

variable {k : Type u} [Field k] {R : {R : CommDGAlgCat.{u} k // IsSemifree R}}

/-- The tuple of the path objects. -/
noncomputable def pathTuple (Y : SemifreeOperators R.1) (d : SimplexCategoryᵒᵖ) :
    SemifreeOperators R.1 :=
  ⟨Y.index, fun j => DGModule.pathObject (Y.obj j) d⟩

variable (Y : SemifreeOperators R.1) (d : SimplexCategoryᵒᵖ)

/-- The comparisons of the path objects are the coefficients of a simplex of maps. -/
theorem exists_pathEval : ∃ F : (sHom (pathTuple Y d).space Y.space).obj d,
    spaceCoefficients F =
      unfoldTuple (n := Y.index) (P := (pathTuple Y d).obj) (Q := Y.obj)
        fun j => DGModule.pathUnfold (Y.obj j) d :=
  exists_spaceCoefficients_eq _ rfl

/-- The universal simplex of maps out of the tuple of path objects. -/
noncomputable def pathEval : (sHom (pathTuple Y d).space Y.space).obj d :=
  (exists_pathEval Y d).choose

/-- The coefficients of the universal simplex. -/
theorem spaceCoefficients_pathEval : spaceCoefficients (pathEval Y d) =
    unfoldTuple (n := Y.index) (P := (pathTuple Y d).obj) (Q := Y.obj)
      fun j => DGModule.pathUnfold (Y.obj j) d :=
  (exists_pathEval Y d).choose_spec

/-- Maps into the tuple of path objects are the simplices of maps into the tuple. -/
theorem sComp_pathEval_bijective (X : (operatorSpaces R).Obj) :
    Function.Bijective fun f : X ⟶ (pathTuple Y d).space =>
      CoherentNerve.sComp (CoherentNerve.constSimplex f d) (pathEval Y d) := by
  let X' : SemifreeOperators R.1 := X
  have key : ∀ F : X' ⟶ pathTuple Y d,
      spaceCoefficients (X := X') (Y := Y) (CoherentNerve.sComp
        (CoherentNerve.constSimplex ((operatorFunctor R).map F) d) (pathEval Y d)) =
      F.1 ≫ unfoldTuple (n := Y.index) (P := (pathTuple Y d).obj) (Q := Y.obj)
        fun j => DGModule.pathUnfold (Y.obj j) d := by
    intro F
    refine (spaceCoefficients_sComp (X := X') (Y := pathTuple Y d) (Z := Y) _ _).trans ?_
    refine (congrArg (· ≫ _) (spaceCoefficients_constSimplex F d)).trans ?_
    exact (Category.assoc _ _ _).trans
      (congrArg (F.1 ≫ ·) (spaceCoefficients_pathEval Y d))
  have hu := fun (C : X'.toTuple.toModuleTuple ⟶ Y.toTuple.level d) hC =>
    existsUnique_comp_unfoldTuple (n := Y.index) (P := (pathTuple Y d).obj) (Q := Y.obj) (W := X')
      (fun j => DGModule.pathUnfold (Y.obj j) d)
      (fun j => (formsTriangularBasis R.1 d).unfold_bijective (DGModule.levelMod (Y.obj j) d))
      (fun j _ _ hy =>
        (formsTriangularBasis R.1 d).exists_unfold_eq (DGModule.levelMod (Y.obj j) d) hy) C hC
  refine ⟨fun f g h => ?_, fun s => ?_⟩
  · obtain ⟨F, rfl⟩ := (operatorFunctor_bijective X' (pathTuple Y d)).2 f
    obtain ⟨G, rfl⟩ := (operatorFunctor_bijective X' (pathTuple Y d)).2 g
    have hC := (congrArg ModuleTuple.Hom.algHom (key F)).symm.trans (spaceCoefficients_algHom _)
    exact congrArg (operatorFunctor R).map
      ((hu _ hC).unique rfl (((key G).symm.trans (congrArg spaceCoefficients h.symm)).trans (key F)))
  · obtain ⟨F, hF, -⟩ := hu (spaceCoefficients (X := X') (Y := Y) s) (spaceCoefficients_algHom _)
    exact ⟨(operatorFunctor R).map F, spaceCoefficients_injective ((key F).trans hF)⟩

variable (R)

/-- The quasi-isomorphisms of tuples, in the simplicial category. -/
def operatorQuasiIsos : MorphismProperty (operatorSpaces R).Obj := fun X Y f =>
  ∃ F : @Quiver.Hom (SemifreeOperators R.1) _ X Y,
    ModuleTuple.IsQuasiIso F.1 ∧ (operatorFunctor R).map F = f

variable {R Y d}

/-- Quasi-isomorphisms at every position give a quasi-isomorphism of tuples. -/
theorem isQuasiIso_unaryHom_id {A : CommDGAlgCat.{u} k} {n : FinPtd.{u}}
    {M N : Fin n.card → DGModule A.obj} (f : ∀ j, M j ⟶ N j)
    (hf : ∀ j, DGModule.quasiIsomorphisms A.obj (f j)) :
    ModuleTuple.IsQuasiIso (ModuleTuple.unaryHom (X := ⟨A, n, M⟩) (Y := ⟨A, n, N⟩) (𝟙 A) (𝟙 n) id
      (fun j => ModuleTuple.fibre_id j) fun j => ModuleTuple.toRestrictId (f j)) := by
  refine ⟨inferInstanceAs (IsIso (𝟙 n)), fun a j haj l => ?_⟩
  obtain rfl : a = j := Option.some_injective _ haj
  have hs : ∀ (z : ∀ b, (M b).Homog) (w : (M a).Homog), (DGModule.slot z a w a).val = w.val :=
    fun z w => by simp
  obtain ⟨h₁, h₂⟩ := hf a l
  refine ⟨fun y hy => ?_, fun x hx hb => h₂ x hx ?_⟩
  · obtain ⟨x, hx, hxy⟩ := h₁ y hy
    refine ⟨x, hx, ?_⟩
    exact (congrArg (fun w => (f a).toLinearMap w - y ∈ (N a).boundaries l) (hs _ _)).mpr hxy
  · exact (congrArg (fun w => (f a).toLinearMap w ∈ (N a).boundaries l) (hs _ _)).mp hb

variable [CharZero k]

/-- The projection of the path objects at a vertex is a quasi-isomorphism. -/
theorem operatorQuasiIsos_projection (v : d ⟶ op ⦋0⦌) :
    operatorQuasiIsos R ((homEquiv' (pathTuple Y d).space Y.space).symm
        ((sHom (pathTuple Y d).space Y.space).map v (pathEval Y d))) := by
  let p : pathTuple Y d ⟶ Y :=
    ⟨ModuleTuple.unaryHom (X := (pathTuple Y d).toModuleTuple) (Y := Y.toModuleTuple) (𝟙 R.1)
      (𝟙 _) id (fun j => ModuleTuple.fibre_id j)
      (fun j => ModuleTuple.toRestrictId (DGModule.pathVertex (Y.obj j) v)), rfl⟩
  refine ⟨p, isQuasiIso_unaryHom_id (fun j => DGModule.pathVertex (Y.obj j) v)
    fun j => DGModule.quasiIsomorphisms_pathVertex (Y.obj j) v, ?_⟩
  refine (Equiv.eq_symm_apply _).2 (spaceCoefficients_injective ?_)
  refine (constants_levelExtension p (op ⦋0⦌)).trans ?_
  rw [spaceCoefficients_map, spaceCoefficients_pathEval]
  refine Eq.trans ?_ (unfoldTuple_levelMap (n := Y.index) (P := (pathTuple Y d).obj) (Q := Y.obj)
    (fun j => DGModule.pathUnfold (Y.obj j) d) v).symm
  rw [constants_eq_unfoldTuple]
  refine ModuleTuple.Hom.ext (Category.id_comp _) (Category.id_comp _) fun j x => ?_
  refine (comp_unfoldTuple_maps (n := Y.index) (P := Y.obj) (Q := Y.obj)
    (fun i => DGModule.constantsMap (Y.obj i) (op ⦋0⦌)) p.1 j x).trans ?_
  exact congrArg (fun g : DGModule.levelModule (Y.obj j) (op ⦋0⦌) ⟶ _ => g.toLinearMap
    ((DGModule.pathUnfold (Y.obj j) d ≫ DGModule.levelModuleMap (Y.obj j) v).toLinearMap (x j).val))
    (DGModule.pointInverse_constantsMap (Y.obj j))

omit [CharZero k] in
/-- Interval maps at every position give a one-simplex of maps from the identity to a map of
tuples over the identity of positions. -/
theorem exists_homotopy_space {Z : SemifreeOperators R.1} (K : Z ⟶ Z) (hK : K.1.indexHom = 𝟙 _)
    (hH : ∀ j, ∃ H : (Z.obj j).toDGModule ⟶ DGModule.levelModule (Z.obj j) (op ⦋1⦌),
      H ≫ DGModule.levelModuleMap (Z.obj j) (SimplexCategory.δ (1 : Fin 2)).op =
          DGModule.constantsMap (Z.obj j) (op ⦋0⦌) ∧
        ∀ x : ∀ a, (Z.obj a).toDGModule.Homog,
          (H ≫ DGModule.levelModuleMap (Z.obj j) (SimplexCategory.δ (0 : Fin 2)).op).toLinearMap
              (x j).val =
            (DGModule.constantsMap (Z.obj j) (op ⦋0⦌)).toLinearMap ((K.1.maps j).toFun x)) :
    ∃ s : (sHom Z.space Z.space) _⦋1⦌,
      (sHom Z.space Z.space).δ 1 s = homEquiv' Z.space Z.space (𝟙 _) ∧
        (sHom Z.space Z.space).δ 0 s =
          homEquiv' Z.space Z.space ((operatorFunctor R).map K) := by
  choose H hH₁ hH₀ using hH
  obtain ⟨s, hs⟩ := exists_spaceCoefficients_eq (X := Z) (Y := Z)
    (unfoldTuple (n := Z.index) (P := Z.obj) (Q := Z.obj) H) rfl
  have hface : ∀ i : Fin 2, spaceCoefficients ((sHom Z.space Z.space).δ i s) =
      unfoldTuple (n := Z.index) (P := Z.obj) (Q := Z.obj)
        fun j => H j ≫ DGModule.levelModuleMap (Z.obj j) (SimplexCategory.δ i).op := fun i => by
    refine (spaceCoefficients_map _ s).trans ?_
    rw [hs]
    exact unfoldTuple_levelMap (n := Z.index) (P := Z.obj) (Q := Z.obj) H _
  refine ⟨s, spaceCoefficients_injective ((hface 1).trans ?_),
    spaceCoefficients_injective ((hface 0).trans ?_)⟩
  · rw [show (fun j => H j ≫ DGModule.levelModuleMap (Z.obj j)
        (SimplexCategory.δ (1 : Fin 2)).op) = fun j => DGModule.constantsMap (Z.obj j) (op ⦋0⦌)
      from funext hH₁, ← constants_eq_unfoldTuple]
    refine Eq.trans ?_ (congrArg (fun h => spaceCoefficients (homEquiv' Z.space Z.space h))
      ((operatorFunctor R).map_id Z))
    exact ((constants_levelExtension (𝟙 Z) (op ⦋0⦌)).trans (Category.id_comp _)).symm
  · refine Eq.trans ?_ (constants_levelExtension K (op ⦋0⦌)).symm
    rw [constants_eq_unfoldTuple]
    refine ModuleTuple.Hom.ext ?_ ((Category.comp_id _).trans hK).symm fun j x => ?_
    · exact ((congrArg (· ≫ (constIncl R.1).app (op ⦋0⦌)) K.2).trans (Category.id_comp _)).symm
    · exact (hH₀ j x).trans (comp_unfoldTuple_maps (n := Z.index) (P := Z.obj) (Q := Z.obj)
        (fun i => DGModule.constantsMap (Z.obj i) (op ⦋0⦌)) K.1 j x).symm

omit [CharZero k] in
/-- The coherent nerve inverts the quasi-isomorphisms of tuples. -/
theorem exists_invStruct_of_isQuasiIso {X Y : SemifreeOperators R.1} (F : X ⟶ Y)
    (hF : ModuleTuple.IsQuasiIso F.1) :
    ∃ e : SSet.Edge (X := SimplicialNerve (operatorSpaces R).Obj)
        ((CoherentNerve.ofNerve _).app _ (nerveEquiv.symm X.space))
        ((CoherentNerve.ofNerve _).app _ (nerveEquiv.symm Y.space)),
      e.edge = (CoherentNerve.ofNerve (operatorSpaces R).Obj).app (op ⦋1⦌)
          (ComposableArrows.mk₁ ((operatorFunctor R).map F)) ∧
        Nonempty e.InvStruct := by
  obtain ⟨src, hsrc, g, hg, hFu⟩ := ModuleTuple.exists_unaryHom_of_isQuasiIso (R := R.1)
    (M := fun a => (X.obj a).toDGModule) (N := fun j => (Y.obj j).toDGModule) F.1 F.2 hF
  have : IsIso F.1.indexHom := hF.1
  let α := F.1.indexHom
  choose tgt htgt using fun a : Fin X.index.card =>
    ModuleTuple.exists_fibre_eq_singleton (inv α) a
  have hαtgt : ∀ a, α a = some (tgt a) := by
    intro a
    have h₂ : (α a).bind (inv α) = some a := congrFun (IsIso.hom_inv_id α) a
    obtain ⟨j, hj, hj'⟩ := Option.bind_eq_some_iff.1 h₂
    have hm : j ∈ fibre (inv α) a := mem_fibre.2 hj'
    exact hj.trans (congrArg some (Finset.mem_singleton.1 ((Finset.ext_iff.1 (htgt a) j).1 hm)))
  have hst : ∀ a, src (tgt a) = a := fun a => by
    have hm : a ∈ fibre α (tgt a) := mem_fibre.2 (hαtgt a)
    exact (Finset.mem_singleton.1 ((Finset.ext_iff.1 (hsrc (tgt a)) a).1 hm)).symm
  have hts : ∀ j, tgt (src j) = j := fun j => by
    have hm : src j ∈ fibre α j :=
      (Finset.ext_iff.1 (hsrc j) (src j)).2 (Finset.mem_singleton_self _)
    exact Option.some_injective _ ((hαtgt (src j)).symm.trans (mem_fibre.1 hm))
  have hcomp : ∀ a j, src j = a → ∃ q : (X.obj a).toDGModule ⟶ (Y.obj j).toDGModule,
      DGModule.quasiIsomorphisms R.1.obj q ∧
        (∀ x, (F.1.maps j).toFun x = q.toLinearMap (x a).val) ∧
        ∀ (W : SemifreeOperators R.1) (K : W ⟶ X) x,
          ((K.1 ≫ F.1).maps j).toFun x = q.toLinearMap ((K.1.maps a).toFun x) := by
    rintro a j rfl
    refine ⟨g j, hg j, fun x => ?_, fun W K x => ?_⟩
    · exact (congrArg (fun G : X.toModuleTuple ⟶ Y.toModuleTuple => (G.maps j).toFun x) hFu).trans
        rfl
    · refine (congrArg (fun G : X.toModuleTuple ⟶ Y.toModuleTuple =>
        ((K.1 ≫ G).maps j).toFun x) hFu).trans ?_
      exact ModuleTuple.comp_unaryHom_maps (X := X.toModuleTuple) (Y := Y.toModuleTuple) _ _ src
        hsrc _ K.1 j x
  choose q hq hq₁ hq₂ using fun a => hcomp a (tgt a) (hst a)
  choose r hr₁ hr₂ using fun a => DGModule.exists_interval_inverse (hq a)
  let G : Y ⟶ X :=
    ⟨ModuleTuple.unaryHom (X := Y.toModuleTuple) (Y := X.toModuleTuple) (𝟙 R.1) (inv α) tgt htgt
      (fun a => ModuleTuple.toRestrictId (r a)), rfl⟩
  obtain ⟨s, hs₁, hs₀⟩ := exists_homotopy_space (F ≫ G) (IsIso.hom_inv_id α) fun a => by
    obtain ⟨H, hH₁, hH₀⟩ := hr₁ a
    refine ⟨H, hH₁, fun x => ?_⟩
    rw [hH₀]
    refine congrArg (DGModule.constantsMap (X.obj a) (op ⦋0⦌)).toLinearMap ?_
    refine Eq.trans ?_ (ModuleTuple.comp_unaryHom_maps (X := Y.toModuleTuple)
      (Y := X.toModuleTuple) (𝟙 R.1) (inv α) tgt htgt
      (fun b => ModuleTuple.toRestrictId (r b)) F.1 a x).symm
    exact congrArg (r a).toLinearMap (hq₁ a x).symm
  obtain ⟨t, ht₁, ht₀⟩ := exists_homotopy_space (G ≫ F) (IsIso.inv_hom_id α) fun j => by
    suffices h : ∀ a, ∃ H : (Y.obj (tgt a)).toDGModule ⟶
        DGModule.levelModule (Y.obj (tgt a)) (op ⦋1⦌),
        H ≫ DGModule.levelModuleMap (Y.obj (tgt a)) (SimplexCategory.δ (1 : Fin 2)).op =
            DGModule.constantsMap (Y.obj (tgt a)) (op ⦋0⦌) ∧
          ∀ x : ∀ b, (Y.obj b).toDGModule.Homog,
            (H ≫ DGModule.levelModuleMap (Y.obj (tgt a))
              (SimplexCategory.δ (0 : Fin 2)).op).toLinearMap (x (tgt a)).val =
            (DGModule.constantsMap (Y.obj (tgt a)) (op ⦋0⦌)).toLinearMap
              (((G ≫ F).1.maps (tgt a)).toFun x) from hts j ▸ h (src j)
    intro a
    obtain ⟨H, hH₁, hH₀⟩ := hr₂ a
    refine ⟨H, hH₁, fun x => ?_⟩
    rw [hH₀]
    exact congrArg (DGModule.constantsMap (Y.obj (tgt a)) (op ⦋0⦌)).toLinearMap
      (hq₂ a Y G x).symm
  rw [(operatorFunctor R).map_comp] at hs₀ ht₀
  exact CoherentNerve.exists_invStruct_of_homotopies ((operatorFunctor R).map F)
    ((operatorFunctor R).map G) s hs₁ hs₀ t ht₁ ht₀

omit [CharZero k] in
/-- The edges of quasi-isomorphisms of tuples are invertible in the coherent nerve. -/
theorem isInvertibleEdge_operatorQuasiIsos {X Y : (operatorSpaces R).Obj} (f : X ⟶ Y)
    (hf : operatorQuasiIsos R f) :
    InfinityCat.IsInvertibleEdge (SSet.Edge.mk'
      ((CoherentNerve.ofNerve (operatorSpaces R).Obj).app (op ⦋1⦌)
        (ComposableArrows.mk₁ f))) := by
  obtain ⟨F, hF, rfl⟩ := hf
  obtain ⟨e, he, ⟨I⟩⟩ := exists_invStruct_of_isQuasiIso F hF
  exact InfinityCat.isInvertibleEdge_of_edge_eq (f := e) he
    ⟨I.inv, I.inv, ⟨I.homInvId⟩, ⟨I.invHomId⟩⟩

end DerivedGeometry
