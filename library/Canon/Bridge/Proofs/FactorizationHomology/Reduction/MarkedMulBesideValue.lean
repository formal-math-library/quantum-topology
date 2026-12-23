/-
The value of a map on marked discs beside the marked plane.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Products.ReplacedVertices
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.MarkedMulBeside
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.MarkedMulBesideReading
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.MarkedSymMon
import Canon.Lemmas.FactorizationHomology.MarkedMulBesideGauge

/-!
# Families of planes as marked discs

* `FactorizationHomology.Bridge.edgeOfPlanes`, `FactorizationHomology.Bridge.triangleOfPlanes`: the
  morphisms of families of planes and their composites, in the marked discs.
* `FactorizationHomology.Bridge.index_ofHom`,
  `FactorizationHomology.Bridge.isUniversalHom_ofHom`: the values of a symmetric monoidal
  functor at these morphisms.
* `FactorizationHomology.Bridge.isMulBesideLifts_disks`: the two triangles of multiplying beside the
  marked plane.
-/

universe w

open CategoryTheory MonoidalCategory Simplicial Opposite InfinityCat InfinityCat.OperadicNerve
  PrTensor PrTensor.PrOp.Fam

noncomputable section

namespace FactorizationHomology.Bridge

open MarkedPointSurface Mkd2Op

/-- The members of a family are planes, with a marked origin or without. -/
def IsPlanes (X : coveringClass.{w + 1}.Wide) : Prop :=
  ∀ i, X.fam.2 i = plane ∨ X.fam.2 i = markedPlane

/-- A family of planes, as a vertex of marked discs. -/
def vertexOfPlanes (X : coveringClass.{w + 1}.Wide) (hX : IsPlanes X) :
    (Disk2MkdOp.{w + 1}).toSSet _⦋0⦌ :=
  ⟨(partVertex (P := coveringPart.{w}) ⟨X, trivial⟩ : (Mkd2Op.{w + 1}).1 _⦋0⦌),
    mem_disk2MkdOp_of_planes _ fun v i => by
      obtain rfl : v = 𝟙 _ := Subsingleton.elim _ _
      exact hX i⟩

variable {X Y Z : coveringClass.{w + 1}.Wide} {hX : IsPlanes X} {hY : IsPlanes Y}
  {hZ : IsPlanes Z}

/-- A covering morphism of families of planes, as an edge of marked discs. -/
def edgeOfPlanes (f : X ⟶ Y) : SSet.Edge (vertexOfPlanes X hX) (vertexOfPlanes Y hY) :=
  let E := partEdge (P := coveringPart.{w}) (X := ⟨X, trivial⟩) (Y := ⟨Y, trivial⟩) f
  SSet.Edge.mk (X := (Disk2MkdOp.{w + 1}).toSSet)
    ⟨(E.edge : (Mkd2Op.{w + 1}).1 _⦋1⦌), mem_disk2MkdOp_of_planes _ fun v i => by
      obtain ⟨j, rfl⟩ : ∃ j, v = SimplexCategory.const ⦋0⦌ ⦋1⦌ j :=
        ⟨_, SimplexCategory.eq_const_of_zero v⟩
      fin_cases j
      exacts [hX i, hY i]⟩ (Subtype.ext E.src_eq) (Subtype.ext E.tgt_eq)

/-- The triangle of a composite in marked discs. -/
def triangleOfPlanes (f : X ⟶ Y) (g : Y ⟶ Z) : SSet.Edge.CompStruct
    (edgeOfPlanes (hX := hX) (hY := hY) f) (edgeOfPlanes (hX := hY) (hY := hZ) g)
    (edgeOfPlanes (f ≫ g)) :=
  let t := partTriangle (P := coveringPart.{w}) (X := ⟨X, trivial⟩) (Y := ⟨Y, trivial⟩)
    (Z := ⟨Z, trivial⟩) f g (Path.refl (f ≫ g))
  SSet.Edge.CompStruct.mk (X := (Disk2MkdOp.{w + 1}).toSSet)
    ⟨(t.simplex : (Mkd2Op.{w + 1}).1 _⦋2⦌), mem_disk2MkdOp_of_planes _ fun v i => by
      obtain ⟨j, rfl⟩ : ∃ j, v = SimplexCategory.const ⦋0⦌ ⦋2⦌ j :=
        ⟨_, SimplexCategory.eq_const_of_zero v⟩
      fin_cases j
      exacts [hX i, hY i, hZ i]⟩ (Subtype.ext t.d₂) (Subtype.ext t.d₀) (Subtype.ext t.d₁)

variable {k : Type w} [CommRing k] {H : (Disk2MkdOp.{w + 1}).toSSet ⟶ PrOp.{w} k}

/-- The map of indices of the value at a morphism is that of the morphism. -/
theorem index_ofHom (hH : H ≫ PrOp.proj k = (Disk2MkdOp.{w + 1}).ι ≫ (Mkd2Op.{w + 1}).2)
    (f : X ⟶ Y) : ∃ (hm : ((CellMap.ofHom H).obj (vertexOfPlanes X hX)).1 = X.fam.1)
      (hn : ((CellMap.ofHom H).obj (vertexOfPlanes Y hY)).1 = Y.fam.1), ∀ i,
        (PrOp.Fam.Hom.index ((CellMap.ofHom H).map (edgeOfPlanes (hX := hX) (hY := hY) f)) i).map
          (Fin.cast hn) = Fam.Hom.index f.1 (Fin.cast hm i) := by
  let D := CellMap.ofHom H
  have hD : D.toHom = H := CellMap.toHom_ofHom H
  have h : ComposableArrows.mk₁ (X₀ := FinPtd.of.{w + 2} (D.obj (vertexOfPlanes X hX)).1)
      (X₁ := FinPtd.of (D.obj (vertexOfPlanes Y hY)).1)
        (PrOp.Fam.Hom.index (D.map (edgeOfPlanes (hX := hX) (hY := hY) f))) =
      ComposableArrows.mk₁ (X₀ := FinPtd.of.{w + 2} X.fam.1) (X₁ := FinPtd.of Y.fam.1)
        (Fam.Hom.index f.1) :=
    (PrOp.proj_app_edge _).symm.trans ((congrArg (fun E => (PrOp.proj k).app (op ⦋1⦌) E)
      (D.toHom_app_edge (edgeOfPlanes f)).symm).trans ((congrArg (fun F : _ ⟶ PrOp.{w} k =>
        (F ≫ PrOp.proj k).app (op ⦋1⦌) (edgeOfPlanes (hX := hX) (hY := hY) f).edge) hD).trans
          ((ConcreteCategory.congr_hom (congr_app hH (op ⦋1⦌)) _).trans
            (OperadicNerve.proj_app_edge _))))
  generalize PrOp.Fam.Hom.index (D.map (edgeOfPlanes (hX := hX) (hY := hY) f)) = α at h ⊢
  change ∃ (hm : (D.obj (vertexOfPlanes X hX)).1 = _) (hn : (D.obj (vertexOfPlanes Y hY)).1 = _), _
  revert α
  generalize (D.obj (vertexOfPlanes X hX)).1 = n
  generalize (D.obj (vertexOfPlanes Y hY)).1 = m
  intro α h
  obtain rfl : n = X.fam.1 :=
    congrArg (fun F : ComposableArrows FinPtd.{w + 2} 1 => (F.obj 0).card) h
  obtain rfl : m = Y.fam.1 :=
    congrArg (fun F : ComposableArrows FinPtd.{w + 2} 1 => (F.obj 1).card) h
  obtain ⟨h₀, h₁, h₂⟩ := (InfinityCat.mk₁_eq_mk₁_iff _ _).1 h
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at h₂
  refine ⟨rfl, rfl, fun i => ?_⟩
  simp [h₂]

/-- The value at a morphism that is coCartesian has universal coordinates. -/
theorem isUniversalHom_ofHom
    (hH : IsSymMonFunctor ((Disk2MkdOp.{w + 1}).ι ≫ (Mkd2Op.{w + 1}).2) (PrOp.proj k) H)
    {f : X ⟶ Y} (hf : IsCoCartesianEdge (Mkd2Op.{w + 1}).2 ⟨edge f.1, Mkd2Op.edge_mem _ f.2⟩) :
    IsUniversalHom ((CellMap.ofHom H).map (edgeOfPlanes (hX := hX) (hY := hY) f)) :=
  isUniversalHom_of_isSymMonFunctor hH
    (isCoCartesianEdge_fullSubcomplex_ι_comp _ _ (edgeOfPlanes (hX := hX) (hY := hY) f).edge hf) _
    ((congrArg (fun F : _ ⟶ PrOp.{w} k => F.app (op ⦋1⦌) (edgeOfPlanes f).edge)
      (CellMap.toHom_ofHom H)).symm.trans ((CellMap.ofHom H).toHom_app_edge _))

/-- Forgetting the marked plane is coCartesian. -/
theorem isCoCartesianEdge_keepLastTwo (A B C : MarkedPointSurface.{w + 1}) :
    IsCoCartesianEdge (Mkd2Op.{w + 1}).2
      ⟨edge (keepLastTwo A B C).1, Mkd2Op.edge_mem _ (keepLastTwo A B C).2⟩ := by
  refine IsMarkedCover.isCoCartesianEdge (F := (keepLastTwo A B C).1) fun j y => ?_
  fin_cases j
  · exact ⟨(1 : Fin 3), rfl, y, (congrArg (fun g => MarkedPointSurface.forget.map g y)
      (slot_eq (keepLastTwo A B C).1 rfl rfl)).trans (MarkedPointSurface.forget.map_id_apply B y)⟩
  · exact ⟨(2 : Fin 3), rfl, y, (congrArg (fun g => MarkedPointSurface.forget.map g y)
      (slot_eq (keepLastTwo A B C).1 rfl rfl)).trans (MarkedPointSurface.forget.map_id_apply C y)⟩

/-- The morphism from two marked surfaces to the first. -/
def keepFirstOfPair (A B : MarkedPointSurface.{w + 1}) : markedPair A B ⟶ markedOne A :=
  ⟨⟨fun (i : Fin 2) => match i with
      | 0 => Sum.inr ⟨(0 : Fin 1), 𝟙 A⟩
      | 1 => Sum.inl PUnit.unit, fun _ _ f _ => injective_markedForget_map f,
      fun i i' j f f' hne h h' => by
        fin_cases i <;> fin_cases i' <;> first
          | exact absurd rfl hne
          | exact absurd h Sum.inl_ne_inr
          | exact absurd h' Sum.inl_ne_inr⟩,
    fun j q _ => by
      obtain rfl : j = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
      exact ⟨(0 : Fin 2), 𝟙 A, rfl, q, MarkedPointSurface.forget.map_id_apply A q⟩⟩

/-- The morphism from three marked surfaces to the first. -/
def keepFirstOfTriple (A B C : MarkedPointSurface.{w + 1}) : markedTriple A B C ⟶ markedOne A :=
  ⟨⟨fun (i : Fin 3) => match i with
      | 0 => Sum.inr ⟨(0 : Fin 1), 𝟙 A⟩
      | 1 => Sum.inl PUnit.unit
      | 2 => Sum.inl PUnit.unit, fun _ _ f _ => injective_markedForget_map f,
      fun i i' j f f' hne h h' => by
        fin_cases i <;> fin_cases i' <;> first
          | exact absurd rfl hne
          | exact absurd h Sum.inl_ne_inr
          | exact absurd h' Sum.inl_ne_inr⟩,
    fun j q _ => by
      obtain rfl : j = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
      exact ⟨(0 : Fin 3), 𝟙 A, rfl, q, MarkedPointSurface.forget.map_id_apply A q⟩⟩

theorem isCoCartesianEdge_keepFirstOfPair (A B : MarkedPointSurface.{w + 1}) :
    IsCoCartesianEdge (Mkd2Op.{w + 1}).2
      ⟨edge (keepFirstOfPair A B).1, Mkd2Op.edge_mem _ (keepFirstOfPair A B).2⟩ :=
  IsMarkedCover.isCoCartesianEdge (F := (keepFirstOfPair A B).1) fun j y => by
    obtain rfl : j = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    exact ⟨(0 : Fin 2), rfl, y, (congrArg (fun g => MarkedPointSurface.forget.map g y)
      (slot_eq (keepFirstOfPair A B).1 rfl rfl)).trans
        (MarkedPointSurface.forget.map_id_apply A y)⟩

theorem isCoCartesianEdge_keepFirstOfTriple (A B C : MarkedPointSurface.{w + 1}) :
    IsCoCartesianEdge (Mkd2Op.{w + 1}).2
      ⟨edge (keepFirstOfTriple A B C).1, Mkd2Op.edge_mem _ (keepFirstOfTriple A B C).2⟩ :=
  IsMarkedCover.isCoCartesianEdge (F := (keepFirstOfTriple A B C).1) fun j y => by
    obtain rfl : j = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    exact ⟨(0 : Fin 3), rfl, y, (congrArg (fun g => MarkedPointSurface.forget.map g y)
      (slot_eq (keepFirstOfTriple A B C).1 rfl rfl)).trans
        (MarkedPointSurface.forget.map_id_apply A y)⟩

/-- Multiplying two planes beside the marked one keeps the marked one. -/
theorem markedMulBeside_comp_keepFirst :
    markedMulBeside.{w + 1} ≫ keepFirstOfPair markedPlane plane =
      keepFirstOfTriple markedPlane plane plane := by
  refine FamClass.wide_ext (Subtype.ext (funext fun i => ?_))
  fin_cases i
  · exact congrArg (fun g => Sum.inr (⟨(0 : Fin 1), g⟩ : Σ _ : Fin 1, markedPlane ⟶ markedPlane))
      (Category.comp_id _)
  · rfl
  · rfl

/-- The two triangles of multiplying beside the marked plane. -/
theorem isMulBesideLifts_disks {h₃ : IsPlanes (markedTriple markedPlane.{w + 1} plane plane)}
    {h₂ : IsPlanes (markedPair markedPlane.{w + 1} plane)}
    {h₂' : IsPlanes (markedPair plane.{w + 1} plane)} {h₁ : IsPlanes (markedOne plane.{w + 1})} :
    IsMulBesideLifts
      (triangleOfPlanes (hX := h₃) (hY := h₂) (hZ := h₁) markedMulBeside
        (inertTo (markedPair markedPlane plane) (1 : Fin 2))).simplex.1
      (triangleOfPlanes (hX := h₃) (hY := h₂') (hZ := h₁) (keepLastTwo markedPlane plane plane)
        planesMulHom).simplex.1 :=
  ⟨isFirstMarkedLiftUpTo_partTriangle
      (fun i => by fin_cases i <;> rfl) (fun i => by fin_cases i <;> rfl)
      (fun i => by fin_cases i; rfl) forgetFam_obj_triple forgetFam_obj_pair forgetFam_obj_plane
      forgetFam_markedMulBeside forgetFam_markedPair_inertTo_one
      (fun _ => by decide) (fun _ => by decide) (fun h => absurd h (by decide)),
    isFirstMarkedLiftUpTo_partTriangle
      (fun i => by fin_cases i <;> rfl) (fun i => by fin_cases i <;> rfl)
      (fun i => by fin_cases i; rfl) forgetFam_obj_triple forgetFam_obj_twoPlanes
      forgetFam_obj_plane forgetFam_keepLastTwo forgetFam_planesMulHom
      (fun _ => by decide) (fun h => absurd h (by decide)) (fun h => absurd h (by decide))⟩

/-- The indices of the value at a morphism followed by an equivalence. -/
theorem index_ofHom_comp (hH : H ≫ PrOp.proj k = (Disk2MkdOp.{w + 1}).ι ≫ (Mkd2Op.{w + 1}).2)
    (f : X ⟶ Y) {W : PrOp.Fam.{w} k} {L : (CellMap.ofHom H).obj (vertexOfPlanes Y hY) ⟶ W}
    (hL : CellMap.IsOverEquiv L) :
    ∃ (hm : ((CellMap.ofHom H).obj (vertexOfPlanes X hX)).1 = X.fam.1)
      (hn : W.1 = Y.fam.1), ∀ i j,
        PrOp.Fam.Hom.index ((CellMap.ofHom H).map (edgeOfPlanes (hX := hX) (hY := hY) f) ≫ L) i =
          some j ↔ Fam.Hom.index f.1 (Fin.cast hm i) = some (Fin.cast hn j) := by
  obtain ⟨hm, hn, h⟩ := index_ofHom (hX := hX) (hY := hY) hH f
  obtain ⟨hW, h'⟩ := hL.exists_index
  refine ⟨hm, hW.symm.trans hn, fun i j => ?_⟩
  rw [PrOp.Fam.Hom.index_comp, ← h i]
  cases PrOp.Fam.Hom.index ((CellMap.ofHom H).map (edgeOfPlanes (hX := hX) (hY := hY) f)) i with
  | none => exact ⟨fun e => (Option.some_ne_none _ e.symm).elim,
      fun e => (Option.some_ne_none _ e.symm).elim⟩
  | some l =>
    refine (Eq.congr_left (h' l)).trans ?_
    simp only [Option.map_some, Option.some_inj, Fin.ext_iff, Fin.val_cast]

theorem isPlanes_triple : IsPlanes (markedTriple markedPlane.{w + 1} plane plane) := fun i => by
  fin_cases i
  exacts [.inr rfl, .inl rfl, .inl rfl]

theorem isPlanes_pair : IsPlanes (markedPair markedPlane.{w + 1} plane) := fun i => by
  fin_cases i
  exacts [.inr rfl, .inl rfl]

theorem isPlanes_twoPlanes : IsPlanes (markedPair plane.{w + 1} plane) := fun i => by
  fin_cases i
  exacts [.inl rfl, .inl rfl]

theorem isPlanes_plane : IsPlanes (markedOne plane.{w + 1}) := fun i => by
  fin_cases i
  exact .inl rfl

theorem isPlanes_markedPlane : IsPlanes (markedOne markedPlane.{w + 1}) := fun i => by
  fin_cases i
  exact .inr rfl

/-- The marked plane and two planes. -/
abbrev vTriple := vertexOfPlanes _ isPlanes_triple.{w}
/-- The marked plane and a plane. -/
abbrev vPair := vertexOfPlanes _ isPlanes_pair.{w}
/-- Two planes. -/
abbrev vPlanes := vertexOfPlanes _ isPlanes_twoPlanes.{w}
/-- The plane. -/
abbrev vPlane := vertexOfPlanes _ isPlanes_plane.{w}
/-- The plane with its origin marked, as an object of the marked discs. -/
abbrev markedDisc := vertexOfPlanes _ isPlanes_markedPlane.{w}

theorem actionTensorHom_comp_proj_zero {A M : Pr.{w, w, w+1} k} [MonoidalCategory A.carrier]
    (hA : IsCocontinuousMultilinear k (uncurry₂ (curriedTensor A.carrier))) :
    actionTensorHom A M hA ≫ Hom.proj (pair M A) 0 = Hom.proj (triple M A A) 0 := by
  refine Subtype.ext (Prod.ext (funext fun o => ?_) rfl)
  rcases o with _ | i
  · rfl
  · fin_cases i
    · exact (Hom.index_proj_self (pair M A) 0).trans (Hom.index_proj_self (triple M A A) 0).symm
    · exact (Hom.index_proj_of_ne (pair M A) (show ¬ (1 : Fin 2) = 0 by decide)).trans
        (Hom.index_proj_of_ne (triple M A A) (show ¬ (1 : Fin 3) = 0 by decide)).symm
    · exact (Hom.index_proj_of_ne (pair M A) (show ¬ (1 : Fin 2) = 0 by decide)).trans
        (Hom.index_proj_of_ne (triple M A A) (show ¬ (2 : Fin 3) = 0 by decide)).symm

theorem tripleSndThd_comp_proj (M A : Pr.{w, w, w+1} k) :
    Hom.tripleSndThd M A A ≫ Hom.proj (pair A A) 0 = Hom.proj (triple M A A) 1 ∧
      Hom.tripleSndThd M A A ≫ Hom.proj (pair A A) 1 = Hom.proj (triple M A A) 2 := by
  constructor
  · refine Subtype.ext (Prod.ext (funext fun o => ?_) rfl)
    rcases o with _ | i
    · rfl
    · fin_cases i
      · exact (Hom.index_proj_of_ne (triple M A A) (show ¬ (0 : Fin 3) = 1 by decide)).symm
      · exact (Hom.index_proj_self (pair A A) 0).trans (Hom.index_proj_self (triple M A A) 1).symm
      · exact (Hom.index_proj_of_ne (pair A A) (show ¬ (1 : Fin 2) = 0 by decide)).trans
          (Hom.index_proj_of_ne (triple M A A) (show ¬ (2 : Fin 3) = 1 by decide)).symm
  · refine Subtype.ext (Prod.ext (funext fun o => ?_) rfl)
    rcases o with _ | i
    · rfl
    · fin_cases i
      · exact (Hom.index_proj_of_ne (triple M A A) (show ¬ (0 : Fin 3) = 2 by decide)).symm
      · exact (Hom.index_proj_of_ne (pair A A) (show ¬ (0 : Fin 2) = 1 by decide)).trans
          (Hom.index_proj_of_ne (triple M A A) (show ¬ (1 : Fin 3) = 2 by decide)).symm
      · exact (Hom.index_proj_self (pair A A) 1).trans (Hom.index_proj_self (triple M A A) 2).symm

end FactorizationHomology.Bridge

end
