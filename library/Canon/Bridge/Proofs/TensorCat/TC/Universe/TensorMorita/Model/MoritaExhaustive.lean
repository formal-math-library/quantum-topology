import Canon.Bridge.Proofs.TensorCat.TC.Universe.TensorMorita.Model.MoritaObjects
import Canon.Bridge.Proofs.TensorCat.TC.Universe.TensorMorita.Model.StageCells
import Canon.Bridge.Proofs.TensorCat.TC.Universe.TensorMorita.Model.StringHomFibrations

/-!
# The cells exhaust the space of a diagram of strings

Every component of morphisms of the space of a diagram of strings is that of a cell of cell data:
the stages induce weak equivalences on morphisms of every dimension, and an invertible string
between diagrams on an edge with fixed ends gives a path in the classification.

See more: Douglas, Schommer-Pries, Snyder, *Dualizable tensor categories*, Section 2.2.
-/

universe w

open CategoryTheory Simplicial Opposite Limits

namespace Canon

open MultiSimplicialSpace TensorMoritaDiagram

attribute [local instance] BimoduleCategory.regular

/-- A map of diagrams of simplicial sets commutes with restriction on vertices. -/
theorem NatTrans.app_naturality_vertex {J : Type} [Category J] {A B : J ⥤ SSet.{w}} (τ : A ⟶ B)
    {a b : J} (q : a ⟶ b) (e : (A.obj a) _⦋0⦌) :
    (τ.app b).app (op ⦋0⦌) ((A.map q).app (op ⦋0⦌) e) =
      (B.map q).app (op ⦋0⦌) ((τ.app a).app (op ⦋0⦌) e) :=
  ConcreteCategory.congr_hom (NatTrans.congr_app (τ.naturality q) (op ⦋0⦌)) e

namespace TensorMoritaDiagram

variable (P : TensorMoritaDiagram.{w})

/-- The strings over one point in their replacement. -/
noncomputable abbrev toReplacedStrings : P.stringSpace.level 1 ⟶ P.replacedStrings.level 1 :=
  TensorMoritaCells.mapLevel (Z := P.replacedStrings) (InjectiveReplacement.unit P.stringSpace) 1

/-- The strings over one point are weakly equivalent to their replacement. -/
theorem isLevelwiseWeakEquivalence_toReplacedStrings :
    IsLevelwiseWeakEquivalence P.toReplacedStrings := fun k ↦
  InjectiveReplacement.isLevelwiseWeakEquivalence_unit P.stringSpace (SegalGamma.mk 1, k)

end TensorMoritaDiagram

namespace TensorMoritaCellData

variable {k : Type w} [Field k] {P : TensorMoritaDiagram.{w}} (d : TensorMoritaCellData k P)

/-- An invertible string between diagrams on an edge which fixes their ends gives a path between
their classified morphisms. -/
theorem π₀_mk_classifyObject_of_isInvertibleString (h : P.IsStringDiagram) {Z : GammaSpace.{w} 3}
    {η : P.stringSpace ⟶ Z} (hZ : IsInjectivelyFibrant Z) (hη : IsLevelwiseWeakEquivalence η)
    {C D : FiniteTensorCat.{w, w, w + 1} k} {f : P.cat 1 1 1}
    (hf : IsInvertibleString (P.column (SegalGamma.mk 1) (op ⦋1⦌)) f)
    (hA : ∀ i : Fin 2, (P.restrA 1 (SimplexCategory.δ i) 1).obj f =
      (P.restrB 1 0 (SimplexCategory.σ 0)).obj (d.obj (![D, C] i)))
    [∀ l, SSet.Quasicategory ((directionVertices 0
      (Hom (Object.map (TensorMoritaCells.mapLevel η 1) (d.objCell C))
        (Object.map (TensorMoritaCells.mapLevel η 1) (d.objCell D)))).obj l)]
    {v w : (Hom (d.objCell C) (d.objCell D)).Object}
    (hv : v.1 = objPoint ((P.restrB 1 1 (SimplexCategory.δ 1)).obj f))
    (hw : w.1 = objPoint ((P.restrB 1 1 (SimplexCategory.δ 0)).obj f)) :
    SSet.π₀.mk (classifyObject 0 (Object.map (mapHom (TensorMoritaCells.mapLevel η 1) _ _) v)) =
      SSet.π₀.mk
        (classifyObject 0 (Object.map (mapHom (TensorMoritaCells.mapLevel η 1) _ _) w)) := by
  let X := Z.level 1
  let T := TensorMoritaCells.mapLevel η 1
  have hX : IsInjectivelyFibrant X := hZ.gammaLevel _
  have hS : IsSegalAlong 1 X := h.isSegalAlong_level hZ hη 1
  let z := MultiSimplex.zero 2
  let H := Hom (Object.map T (d.objCell C)) (Object.map T (d.objCell D))
  let E := directionVertices 1 X
  -- the string as an edge of morphisms
  let e₀ : ((Hom (d.objCell C) (d.objCell D)).obj
      (op ((directionFunctor 0 z).obj ⦋1⦌))) _⦋0⦌ :=
    ⟨objPoint f, (mem_homSubcomplex_vertex_iff _ _ _ _).2
      ⟨(coreNerve_map_objPoint _ _ _).trans ((congrArg objPoint (hA 1)).trans
          (Eq.symm ((coreNerve_map_objPoint _ _ _).trans (congrArg objPoint
            (restr_point_obj _ _ _ _ _))))),
        (coreNerve_map_objPoint _ _ _).trans ((congrArg objPoint (hA 0)).trans
          (Eq.symm ((coreNerve_map_objPoint _ _ _).trans (congrArg objPoint
            (restr_point_obj _ _ _ _ _)))))⟩⟩
  let g : ((directionVertices 0 H).obj (op z)) _⦋1⦌ :=
    ((mapHom T (d.objCell C) (d.objCell D)).app _).app (op ⦋0⦌) e₀
  have hend : ∀ (j : Fin 2) (u : (Hom (d.objCell C) (d.objCell D)).Object),
      u.1 = objPoint ((P.restrB 1 1 (SimplexCategory.δ j)).obj f) →
      ((directionVertices 0 H).obj (op z)).δ j g =
        objectVertex 0 (Object.map (mapHom T _ _) u) (op z) := by
    intro j u hu
    let H₀ := Hom (d.objCell C) (d.objCell D)
    let T₁ := mapHom T (d.objCell C) (d.objCell D)
    let p := (directionFunctor 0 z).map (SimplexCategory.δ j)
    have h₁ : ((directionVertices 0 H).obj (op z)).δ j g =
        (T₁.app (op ((directionFunctor 0 z).obj ⦋0⦌))).app (op ⦋0⦌)
          ((H₀.map p.op).app (op ⦋0⦌) e₀) :=
      (NatTrans.app_naturality_vertex T₁ p.op e₀).symm
    refine h₁.trans (Eq.trans ?_ (map_degenerate T₁ u ((directionFunctor 0 z).obj ⦋0⦌)))
    refine congrArg ((T₁.app _).app (op ⦋0⦌)) (Subtype.ext ?_)
    refine (coreNerve_map_objPoint _ _ _).trans (Eq.trans ?_
      ((congrArg _ hu).trans (coreNerve_map_objPoint _ _ _)).symm)
    exact congrArg objPoint (restr_edge_obj _ rfl _ _).symm
  refine π₀_mk_classifyObject_eq g ?_ (hend 1 v hv) (hend 0 w hw)
  -- it is an equivalence among the vertices along the second direction
  let K := (MultiSimplex.cons 2).obj (⦋1⦌, z)
  let u : K ⟶ (![⦋1⦌, ⦋0⦌, ⦋0⦌] : MultiSimplex 3) :=
    Fin.cases (𝟙 (⦋1⦌ : SimplexCategory)) (Fin.cases (𝟙 (⦋0⦌ : SimplexCategory))
      (Fin.cases (𝟙 (⦋0⦌ : SimplexCategory)) fun i ↦ i.elim0))
  have := quasicategory_directionVertices hS (op (![⦋1⦌, ⦋0⦌, ⦋0⦌] : MultiSimplex 3))
  have := quasicategory_directionVertices hS (op K)
  have hg' := SimplicialSpace.IsDiscretelyFibrant.isEquivalenceEdge_of_isInvertibleEdge
    (hS.isDiscretelyFibrant (![⦋1⦌, ⦋0⦌, ⦋0⦌] : MultiSimplex 3))
    (hS.isSegalSpace _) (isInvertibleEdge_columnUnit
      (η := η) (m := 1) (a := 1) ⦋0⦌ hf)
  have hsv : ((secondVertices X _ _).app (op z)).app (op ⦋1⦌) g =
      (E.map u.op).app (op ⦋1⦌) ((P.columnUnit ⦋0⦌ η 1 1 1).app
        (op ⦋0⦌) (TensorMoritaDiagram.stringVertex f (op ⦋0⦌))) := by
    have hvert : TensorMoritaDiagram.stringVertex f (op ⦋0⦌) = objPoint f :=
      ComposableArrows.ext₀ (congrArg Core.mk (ComposableArrows.ext₀ rfl))
    rw [hvert]
    refine (NatTrans.app_naturality_vertex T _ _).symm.trans
      (Eq.trans ?_ (NatTrans.app_naturality_vertex T _ _))
    refine congrArg _ ((coreNerve_map_objPoint _ _ _).trans
      (Eq.trans ?_ (coreNerve_map_objPoint _ _ _).symm))
    exact congrArg objPoint (congrArg (fun R : P.cat 1 1 1 ⥤ P.cat 1 1 1 ↦ R.obj f)
      (restr_congr _ rfl rfl))
  have hmem : ((secondVertices X _ _).app (op z)).app (op ⦋1⦌) g ∈
      (SSet.core (E.obj (op K))).obj (op ⦋1⦌) := by
    rw [hsv]
    exact SSet.edge_mem_core (SSet.isEquivalenceEdge_mk'_app hg' (E.map u.op))
  exact SSet.isEquivalenceEdge_of_edge_eq (e := SSet.Edge.mk' _)
    (ConcreteCategory.congr_hom (((directionVertices 0 H).obj (op z)).map_id (op ⦋1⦌)) g)
    ((preimage_core_secondVertices_le hX hS _ _ (op z)) (op ⦋1⦌) hmem (𝟙 _))

/-- The bimodule categories meet every component of classified morphisms of the replaced
strings. -/
theorem exists_π₀_mk_classifyObject_bimodule (h : P.IsStringDiagram)
    {C D : FiniteTensorCat.{w, w, w + 1} k}
    [∀ l, SSet.Quasicategory ((directionVertices 0
      (Hom (Object.map P.toReplacedStrings (d.objCell C))
        (Object.map P.toReplacedStrings (d.objCell D)))).obj l)]
    (hT : IsLevelwiseWeakEquivalence (mapHom P.toReplacedStrings (d.objCell C) (d.objCell D)))
    (w : (classify 0 (Hom (Object.map P.toReplacedStrings (d.objCell C))
      (Object.map P.toReplacedStrings (d.objCell D)))).Object) :
    ∃ M : FiniteBimoduleCat.{w, w, w + 1} k C.carrier D.carrier,
      SSet.π₀.mk (classifyObject 0
        (Object.map (mapHom P.toReplacedStrings _ _) (d.bimoduleCell M))) = SSet.π₀.mk w := by
  have hX : IsInjectivelyFibrant (P.replacedStrings.level 1) :=
    P.isInjectivelyFibrant_replacedStrings.gammaLevel _
  obtain ⟨m, rfl⟩ := exists_classifyObject (i := 0) (X := Hom _ _) w
  obtain ⟨v, hv⟩ := exists_π₀_mk_map hT m
  obtain ⟨M, f, hf, hf₁, hf₀, hl, hr⟩ := d.exists_bimodule
    (pointObj (A := P.cat 1 1 0) v.1) (d.restrA_pointObj_hom v 1) (d.restrA_pointObj_hom v 0)
  have e₁ := d.π₀_mk_classifyObject_of_isInvertibleString h
    P.isInjectivelyFibrant_replacedStrings
    (Z := P.replacedStrings) (η := InjectiveReplacement.unit P.stringSpace)
    (InjectiveReplacement.isLevelwiseWeakEquivalence_unit P.stringSpace) hf
    (fun i ↦ by fin_cases i; exacts [hr, hl]) (v := v) (w := d.bimoduleCell M)
    ((objPoint_pointObj v.1).symm.trans (congrArg objPoint hf₁.symm))
    (congrArg objPoint hf₀.symm)
  exact ⟨M, e₁.symm.trans (π₀_mk_classifyObject_of_π₀ (i := 0)
    (isInjectivelyFibrant_hom _ _ hX)
    (isSegalAlong_hom hX (j := 0) (h.isSegalAlong_replacedStrings 1) _ _) hv)⟩

end TensorMoritaCellData

namespace TensorMoritaCells

variable {k : Type w} [Field k] {P : TensorMoritaDiagram.{w}}

variable [∀ l, SSet.Quasicategory ((directionVertices 1 (P.replacedStrings.level 1)).obj l)]
  [∀ l, SSet.Quasicategory ((directionVertices 0 (P.replacedColumns.level 1)).obj l)]
  [∀ (x y : (P.replacedStrings.level 1).Object) l,
    SSet.Quasicategory ((directionVertices 0 (Hom x y)).obj l)]

/-- Cells exhaust the space of the diagram once their objects do, their classified morphisms
exhaust those of the replaced strings, and they exhaust the higher morphisms of these. -/
theorem isExhaustive_stageCells (hX : IsInjectivelyFibrant (P.replacedStrings.level 1))
    (hB : IsInjectivelyFibrant (P.replacedColumns.level 1))
    (hY : IsInjectivelyFibrant (P.moritaSpace.level 1))
    (hS : IsSegalAlong 1 (P.replacedStrings.level 1))
    (hS₀ : IsSegalAlong 0 (P.replacedColumns.level 1))
    (hE : HasFibrantEnds (classify 1 (P.replacedStrings.level 1)))
    (A : TensorMoritaCells k P.replacedStrings)
    (h₁ : Function.Surjective fun C ↦ SSet.π₀.mk ((P.stageCells hX hB A).obj C))
    (h₂ : ∀ C D (w : (classify 0 (Hom (A.obj C) (A.obj D))).Object),
      ∃ M : FiniteBimoduleCat.{w, w, w + 1} k C.carrier D.carrier,
        SSet.π₀.mk (classifyObject 0 (A.bimodule M)) = SSet.π₀.mk w)
    (h₃ : ∀ {C D : FiniteTensorCat.{w, w, w + 1} k}
      (M N : FiniteBimoduleCat.{w, w, w + 1} k C.carrier D.carrier),
      (Function.Surjective fun F : BimoduleFunctor k C.carrier D.carrier M.carrier N.carrier ↦
          SSet.π₀.mk (A.functor F)) ∧
        (∀ F G : BimoduleFunctor k C.carrier D.carrier M.carrier N.carrier,
          Function.Bijective fun t : F ⟶ G ↦ SSet.π₀.mk (A.transformation t)) ∧
        ∀ {F G : BimoduleFunctor k C.carrier D.carrier M.carrier N.carrier} (t : F ⟶ G),
          IsWeakEquivalence
            (terminal.from (componentsSubcomplex _ {SSet.π₀.mk (A.transformation t)} : SSet))) :
    (P.stageCells hX hB A).IsExhaustive := by
  have hu := P.isLevelwiseWeakEquivalence_toReplacedColumns
  have hv := P.isLevelwiseWeakEquivalence_toMoritaSpace
  have hX₂ : ∀ (x y : (P.replacedStrings.level 1).Object) (M N : (Hom x y).Object),
      IsInjectivelyFibrant (Hom M N) :=
    fun x y M N ↦ isInjectivelyFibrant_hom _ _ (isInjectivelyFibrant_hom x y hX)
  let Φ := fun x y M N ↦
    stagesHomHom P.toReplacedColumns P.toMoritaSpace hB (X := P.replacedStrings.level 1) x y hX M N
  have hΦ : ∀ x y M N, IsLevelwiseWeakEquivalence (Φ x y M N) := fun x y M N ↦
    isLevelwiseWeakEquivalence_stagesHomHom _ _ hB x y hX M N hu hv hY hS hS₀ hE
  have hΦ' : ∀ x y M N F G, IsLevelwiseWeakEquivalence (mapHom (Φ x y M N) F G) :=
    fun x y M N F G ↦ isLevelwiseWeakEquivalence_mapHom_of_fibrant (hΦ x y M N)
      (hX₂ x y M N).kanComplex_obj (fun l ↦ fibration_source_target (hX₂ x y M N) l.unop)
      (isInjectivelyFibrant_hom _ _ (isInjectivelyFibrant_hom _ _ hY)) F G
  refine ⟨h₁, fun C D c ↦ ?_, fun {C D} M N c ↦ ?_, fun {C D M N} F G ↦ ⟨fun s t hst ↦ ?_,
    fun c ↦ ?_⟩, fun {C D M N F G} t ↦ ?_⟩
  · obtain ⟨z, rfl⟩ := c.mk_surjective
    obtain ⟨w, hw⟩ := exists_π₀_mk_map (isLevelwiseWeakEquivalence_stagesClassifiedHom
      P.toReplacedColumns P.toMoritaSpace hB (A.obj C) (A.obj D) hX hu hv hY hS hS₀ hE) z
    obtain ⟨M, hM⟩ := h₂ C D w
    exact ⟨M, (π₀_mk_map _ hM).trans hw⟩
  · obtain ⟨z, rfl⟩ := c.mk_surjective
    obtain ⟨w, hw⟩ := exists_π₀_mk_map (hΦ _ _ (A.bimodule M) (A.bimodule N)) z
    obtain ⟨F, hF⟩ := (h₃ M N).1 (SSet.π₀.mk w)
    exact ⟨F, (π₀_mk_map _ hF).trans hw⟩
  · exact ((h₃ M N).2.1 F G).1 ((π₀_mk_map_iff (hΦ' _ _ _ _ _ _)).1 hst)
  · obtain ⟨z, rfl⟩ := c.mk_surjective
    obtain ⟨w, hw⟩ := exists_π₀_mk_map (hΦ' _ _ _ _ (A.functor F) (A.functor G)) z
    obtain ⟨t, ht⟩ := ((h₃ M N).2.1 F G).2 (SSet.π₀.mk w)
    exact ⟨t, (π₀_mk_map _ ht).trans hw⟩
  · have k₁ := (isInjectivelyFibrant_hom (A.functor F) (A.functor G) (hX₂ _ _ _ _)).kanComplex_obj
      (op (MultiSimplex.zero 0))
    have k₂ := (isInjectivelyFibrant_hom ((P.stageCells hX hB A).functor F)
      ((P.stageCells hX hB A).functor G) (isInjectivelyFibrant_hom _ _
        (isInjectivelyFibrant_hom _ _ hY))).kanComplex_obj (op (MultiSimplex.zero 0))
    exact @isWeakEquivalence_terminal_componentsSubcomplex _ _ k₁ k₂ _
      (hΦ' _ _ _ _ (A.functor F) (A.functor G) (op (MultiSimplex.zero 0)))
      (A.transformation t) ((h₃ M N).2.2 t)

end TensorMoritaCells

namespace TensorMoritaCellData

variable {k : Type w} [Field k] {P : TensorMoritaDiagram.{w}} (d : TensorMoritaCellData k P)

/-- The cells of cell data exhaust the space of the diagram of strings. -/
theorem isExhaustive_moritaCells (h : P.IsStringDiagram) (hs : P.IsSegalDiagram)
    (hS₀ : ∀ m, IsSegalAlong 0 (P.replacedColumns.level m)) :
    d.moritaCells.IsExhaustive := by
  have hE₁ := hs.hasFibrantEnds_stringSpace (P := P)
  have hE₂ := fun x y : (P.stringSpace.level 1).Object ↦ hs.hasFibrantEnds_hom (x := x) (y := y) h
  have hE₃ := fun (x y : (P.stringSpace.level 1).Object) (a b : (Hom x y).Object) ↦
    hs.hasFibrantEnds_hom₂ h a b
  have hS : IsSegalAlong 1 (P.replacedStrings.level 1) := h.isSegalAlong_replacedStrings 1
  have hobj := d.surjective_obj_moritaCells h
    (GammaSpace.kanComplex_classify_obj 1 h.isSegalAlong_replacedStrings) hS (hS₀ 1)
  have hX : IsInjectivelyFibrant (P.replacedStrings.level 1) :=
    P.isInjectivelyFibrant_replacedStrings.gammaLevel _
  have hB : IsInjectivelyFibrant (P.replacedColumns.level 1) :=
    h.isInjectivelyFibrant_replacedColumns.gammaLevel _
  have hY : IsInjectivelyFibrant (P.moritaSpace.level 1) :=
    (InjectiveReplacement.isInjectivelyFibrant
      (GammaSpace.kanComplex_classify_obj 0 hS₀)).gammaLevel _
  have := quasicategory_directionVertices hS
  have := quasicategory_directionVertices (hS₀ 1)
  have : ∀ (x y : (P.replacedStrings.level 1).Object) l,
      SSet.Quasicategory ((directionVertices 0 (Hom x y)).obj l) := fun x y ↦
    quasicategory_directionVertices (isSegalAlong_hom hX (j := 0) hS x y)
  have hT₂ : ∀ x y, IsLevelwiseWeakEquivalence (mapHom P.toReplacedStrings x y) := fun x y ↦
    isLevelwiseWeakEquivalence_mapHom_of_fibrant P.isLevelwiseWeakEquivalence_toReplacedStrings
      (fun _ ↦ P.kanComplex_stringSpace _) hE₁ hX x y
  have hT₃ : ∀ x y a b,
      IsLevelwiseWeakEquivalence (mapHom (mapHom P.toReplacedStrings x y) a b) := fun x y a b ↦
    isLevelwiseWeakEquivalence_mapHom_of_fibrant (hT₂ x y) (kanComplex_hom hE₁ x y) (hE₂ x y)
      (isInjectivelyFibrant_hom _ _ hX) a b
  have hT₄ : ∀ x y a b f g, IsLevelwiseWeakEquivalence
      (mapHom (mapHom (mapHom P.toReplacedStrings x y) a b) f g) := fun x y a b f g ↦
    isLevelwiseWeakEquivalence_mapHom_of_fibrant (hT₃ x y a b) (kanComplex_hom (hE₂ x y) a b)
      (hE₃ x y a b) (isInjectivelyFibrant_hom _ _ (isInjectivelyFibrant_hom _ _ hX)) f g
  rw [d.moritaCells_eq hX hB] at hobj ⊢
  exact TensorMoritaCells.isExhaustive_stageCells hX hB hY hS (hS₀ 1)
    (hs.hasFibrantEnds_classify_replacedStrings h) _ hobj
    (fun C D w ↦ d.exists_π₀_mk_classifyObject_bimodule h (hT₂ _ _) w)
    fun M N ↦ TensorMoritaCells.exhausts_hom_map (η := InjectiveReplacement.unit P.stringSpace)
      (A := d.cells) M N hT₃ hT₄ hE₃
      (fun x y f g l ↦ fibration_source_target
        (isInjectivelyFibrant_hom f g (isInjectivelyFibrant_hom x y hX)) l.unop)
      (d.surjective_π₀_functorCell M N) d.bijective_π₀_transformationCell
      d.isWeakEquivalence_transformationCell

end TensorMoritaCellData

end Canon
