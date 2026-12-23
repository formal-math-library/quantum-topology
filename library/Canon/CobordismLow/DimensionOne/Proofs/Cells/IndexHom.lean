import Canon.CobordismLow.DimensionOne.Proofs.Cells.DiscreteCell
import Canon.CobordismLow.DimensionOne.Proofs.Local.Faces
import Canon.Lemmas.HigherCat.GammaOfFun

/-!
# Maps out of an index and their action on families

A map out of `(⟨r⟩, [k])` is a map of labels and a map of levels.  It acts on families by pulling
back, and its face records the levels met and the labels kept.

## Main definitions

* `CobordismLow.DimensionOne.Cells.indexHom`: the map of indices with given labels and levels.
* `CobordismLow.DimensionOne.Cells.familyCell G`: the discrete cell of a family `G`.

## Main results

* `CobordismLow.DimensionOne.Cells.mem_labels_iff`: the labels of a face.
* `CobordismLow.DimensionOne.Cells.isLocal_preimage_elementMap`: old parts of cells given summand
  by summand.
-/

open CategoryTheory Simplicial Opposite HigherCat

namespace CobordismLow.DimensionOne.Cells

open Local

open Lists

variable {r k : ℕ} {d : Index}

/-- The labels of a map out of an index, as a partial map. -/
abbrev homLabels (u : Index.mk r k ⟶ d) : Fin r → Option (Fin d.1) :=
  Lists.labelMap u.1

/-- The levels of a map out of an index. -/
abbrev homLevels (u : Index.mk r k ⟶ d) : Fin ((d.2.unop 0).len + 1) →o Fin (k + 1) :=
  (u.2.unop 0).toOrderHom

/-- The map of indices with given labels and levels. -/
def indexHom (g : Fin r → Option (Fin d.1))
    (θ : Fin ((d.2.unop 0).len + 1) →o Fin (k + 1)) : Index.mk r k ⟶ d :=
  (SegalGamma.ofFun fun β ↦ (finSuccEquiv d.1).symm (g β),
    Quiver.Hom.op (Fin.cases (SimplexCategory.Hom.mk θ) fun j ↦ j.elim0))

/-- The labels of the map with given labels. -/
theorem homLabels_indexHom (g : Fin r → Option (Fin d.1))
    (θ : Fin ((d.2.unop 0).len + 1) →o Fin (k + 1)) : homLabels (indexHom g θ) = g :=
  funext fun β ↦ (finSuccEquiv d.1).apply_symm_apply (g β)

/-- The levels of the map with given levels. -/
theorem homLevels_indexHom (g : Fin r → Option (Fin d.1))
    (θ : Fin ((d.2.unop 0).len + 1) →o Fin (k + 1)) : homLevels (indexHom g θ) = θ :=
  rfl

/-- Maps out of an index with the same labels and levels are equal. -/
theorem index_hom_ext {u v : Index.mk r k ⟶ d} (hl : homLabels u = homLabels v)
    (hθ : homLevels u = homLevels v) : u = v := by
  refine Prod.ext (SegalGamma.hom_ext fun j ↦ ?_) (Quiver.Hom.unop_inj ?_)
  · obtain rfl | ⟨β, rfl⟩ := Fin.eq_zero_or_eq_succ (j : Fin (r + 1))
    · exact u.1.hom.map_point.trans v.1.hom.map_point.symm
    · exact (finSuccEquiv _).injective (congrFun hl β)
  · funext i
    obtain rfl := Subsingleton.elim i 0
    exact SimplexCategory.Hom.ext _ _ hθ

/-- The labels of a composite out of an index. -/
theorem homLabels_comp {d' : Index} (u : Index.mk r k ⟶ d) (a : d ⟶ d') :
    homLabels (u ≫ a) = fun β ↦ (homLabels u β).bind (Lists.labelMap a.1) := by
  funext β
  simp only [homLabels, Lists.labelMap]
  rw [show (u ≫ a).1 = u.1 ≫ a.1 from rfl, Functor.map_comp]
  rfl

/-- A label is in the face of a map exactly when it is not sent to the base point. -/
theorem mem_labels_iff {u : Index.mk r k ⟶ d} {β : Fin r} :
    β ∈ labels u ↔ homLabels u β ≠ none := by
  refine mem_labels.trans (not_congr ⟨fun h ↦ ?_, fun h ↦ (finSuccEquiv d.1).injective ?_⟩)
  · exact (congrArg (finSuccEquiv d.1) h).trans finSuccEquiv_zero
  · exact Eq.trans h finSuccEquiv_zero.symm

/-- A level is in the face of a map exactly when it is met. -/
theorem mem_face_fst {u : Index.mk r k ⟶ d} {i : Fin (k + 1)} :
    i ∈ (face u).1 ↔ i ∈ Set.range (homLevels u) := by
  simp [face, vertexMap, Local.vertexMap, homLevels]

/-! ### Cells of families -/

variable {ι : Type} (T : ι → Index)

/-- The elements of a sum of corepresentable diagrams. -/
abbrev corepElements : Index ⥤ Type :=
  sigmaElements fun i ↦ coyoneda.obj (op (T i))

/-- The sum of corepresentable diagrams as a discrete diagram. -/
abbrev corepElementsIso : sigmaDiagram (fun i ↦ corep (T i)) ≅ corepElements T ⋙ discrete :=
  sigmaTypesIso fun i ↦ coyoneda.obj (op (T i))

variable {T}

/-- The discrete cell of families chosen at given indices. -/
noncomputable def familyCell (G : ∀ i, listsCat.obj (T i)) :
    corepElements T ⟶ listsCat ⋙ Cat.objects where
  app _ := ↾fun x ↦ (listsCat.map x.2).toFunctor.obj (G x.1)
  naturality _ _ a := ConcreteCategory.hom_ext _ _ fun x ↦
    congrArg (fun F ↦ F.obj (G x.1))
      (congrArg Cat.Hom.toFunctor (listsCat.map_comp x.2 a))

/-- The inclusion of a subdiagram is local when that of its preimage by an isomorphism is. -/
theorem isLocal_ι_of_preimage_iso {X Y : Diagram} (e : X ≅ Y) (S : Sub Y)
    (h : IsLocal (Sub.preimage e.hom S).ι) : IsLocal S.ι := by
  let g := Sub.lift ((Sub.preimage e.hom S).ι ≫ e.hom) S fun z ↦ z.2
  have : IsIso g := isIso_of_bijective g fun d l ↦
    ⟨fun z w hzw ↦ Subtype.ext
        (injective_app_of_mono e.hom d l (congrArg Subtype.val hzw)),
      fun z ↦ by
        have hinv : (e.hom.app d).app l ((e.inv.app d).app l z.1) = z.1 :=
          ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app e.inv_hom_id d) l) z.1
        refine ⟨⟨(e.inv.app d).app l z.1, ?_⟩, Subtype.ext hinv⟩
        change S.Mem ((e.hom.app d).app l _)
        rw [hinv]
        exact z.2⟩
  exact (isLocal_of_isIso g).of_comp_left (h.comp (isLocal_of_isIso e.hom))

/-- The old part of a cell of families is local when its preimage in each summand is. -/
theorem isLocal_preimage_elementMap (G : ∀ i, listsCat.obj (T i)) (V : Sub listsDiagram)
    (h : ∀ i, IsLocal (Sub.preimage (sigmaι i ≫ (corepElementsIso T).hom ≫
      elementMap (familyCell G)) V).ι) :
    IsLocal (Sub.preimage (elementMap (familyCell G)) V).ι :=
  isLocal_ι_of_preimage_iso (corepElementsIso T) _ (isLocal_ι_of_sigmaι _ fun i ↦ h i)

end CobordismLow.DimensionOne.Cells
