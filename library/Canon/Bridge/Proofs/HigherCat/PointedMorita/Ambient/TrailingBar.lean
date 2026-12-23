import Canon.Bridge.Proofs.HigherCat.PointedMorita.Ambient.GridOver
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.ColimitCylinder
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.HomotopyFinal
import Canon.Other.Proofs.Lemmas.HigherCategory.Morita.ActiveInert
import Canon.Other.Proofs.Lemmas.HigherCategory.Morita.Tensor.BarExistence
import Canon.Other.Proofs.Lemmas.HigherCategory.Nerve.Contraction

/-!
# The bar index beside trailing indices of length zero

When the last `r` indices of a multi-simplex have length zero, adjoining the unit cell in these
directions carries the bar index of the first `k` to the whole bar index. This functor is left
adjoint to the projection, so it is final on opposites and colimit cylinders are seen along it.

## Main definitions

* `Canon.MultiSimplex.trailingIncl`

## Main results

* `Canon.MultiSimplex.isColimitCylinder_trailingIncl_iff`
-/

open CategoryTheory MonoidalCategory Opposite Simplicial Limits

universe u

namespace Canon.MultiSimplex

variable {n k r : ℕ}

/-- An isomorphism of multi-simplices keeps every place. -/
theorem val_hom_apply {a b : MultiSimplex n} (e : a ≅ b) (i : Fin n) (j : Fin ((a i).len + 1)) :
    ((e.hom i).toOrderHom j : ℕ) = j := by
  let o : Fin ((a i).len + 1) ≃o Fin ((b i).len + 1) :=
    SimplexCategory.orderIsoOfIso ((Pi.eval (fun _ : Fin n ↦ SimplexCategory) i).mapIso e)
  exact Fin.coe_orderIso_apply o j

/-- An isomorphism of multi-simplices is active. -/
theorem isActive_iso_hom {a b : MultiSimplex n} (e : a ≅ b) : IsActive e.hom := fun i ↦ by
  refine ⟨Fin.ext (val_hom_apply e i 0), Fin.ext ((val_hom_apply e i _).trans ?_)⟩
  exact congrArg SimplexCategory.len (show a i = b i from
    SimplexCategory.skeletal ⟨(Pi.eval (fun _ : Fin n ↦ SimplexCategory) i).mapIso e⟩)

/-- A cellular map after an isomorphism is cellular. -/
theorem isCellular_iso_comp {a b c : MultiSimplex n} (e : a ≅ b) {f : b ⟶ c} (hf : IsCellular f) :
    IsCellular (e.hom ≫ f) := fun i j ↦ by
  have hl : (a i).len = (b i).len := congrArg SimplexCategory.len (show a i = b i from
    SimplexCategory.skeletal ⟨(Pi.eval (fun _ : Fin n ↦ SimplexCategory) i).mapIso e⟩)
  have h₁ : (e.hom i).toOrderHom j.succ = (Fin.cast hl j).succ := Fin.ext (val_hom_apply e i _)
  have h₀ : (e.hom i).toOrderHom j.castSucc = (Fin.cast hl j).castSucc :=
    Fin.ext (val_hom_apply e i _)
  change ((f i).toOrderHom ((e.hom i).toOrderHom j.succ) : ℕ) ≤
    (f i).toOrderHom ((e.hom i).toOrderHom j.castSucc) + 1
  rw [h₁, h₀]
  exact hf i _

/-- A map of multi-simplices is given by its two blocks. -/
theorem hom_ext_blocks {a b : MultiSimplex (k + r)} {f g : a ⟶ b}
    (h₁ : (outerProj k r).map f = (outerProj k r).map g)
    (h₂ : (innerProj k r).map f = (innerProj k r).map g) : f = g :=
  funext fun i ↦ by
    induction i using Fin.addCases with
    | left i => exact congrFun h₁ i
    | right i => exact congrFun h₂ i

/-- A map both of whose blocks are active is active. -/
theorem isActive_of_blocks {a b : MultiSimplex (k + r)} {f : a ⟶ b}
    (h₁ : IsActive ((outerProj k r).map f)) (h₂ : IsActive ((innerProj k r).map f)) :
    IsActive f := fun i ↦ by
  induction i using Fin.addCases with
  | left i => exact h₁ i
  | right i => exact h₂ i

/-- Every map into a multi-simplex of lengths zero is cellular. -/
theorem isCellular_of_len_eq_zero {a b : MultiSimplex n} (hb : ∀ i, (b i).len = 0) (f : a ⟶ b) :
    IsCellular f := fun i j ↦ by
  have := ((f i).toOrderHom j.succ).isLt
  have := hb i
  omega

/-- A map both of whose blocks are cellular is cellular. -/
theorem isCellular_of_blocks {a b : MultiSimplex (k + r)} {f : a ⟶ b}
    (h₁ : IsCellular ((outerProj k r).map f)) (h₂ : IsCellular ((innerProj k r).map f)) :
    IsCellular f := fun i ↦ by
  induction i using Fin.addCases with
  | left i => exact h₁ i
  | right i => exact h₂ i

/-- The first block of a map into a multi-simplex joined from its blocks. -/
theorem outerProj_map_join {a : MultiSimplex k} {b : MultiSimplex r} {w : MultiSimplex (k + r)}
    (f : a ⟶ (outerProj k r).obj w) (g : b ⟶ (innerProj k r).obj w) :
    (outerProj k r).map ((joinIndex k r).map (CategoryTheory.Prod.mkHom f g : (a, b) ⟶ _) ≫
      (joinSplitIso k r).hom.app w) = joinIndexOuterIso.hom.app (a, b) ≫ f := by
  have e : (outerProj k r).map ((joinSplitIso k r).hom.app w) =
      joinIndexOuterIso.hom.app ((split k r).obj w) := by
    funext i
    rw [joinSplitIso_hom_app]
    simp [joinIndexOuterIso, NatIso.pi', NatTrans.pi', eqToHom_map]
    rfl
  rw [Functor.map_comp, e]
  exact joinIndexOuterIso.hom.naturality (CategoryTheory.Prod.mkHom f g : (a, b) ⟶ _)

/-- The last block of a map into a multi-simplex joined from its blocks. -/
theorem innerProj_map_join {a : MultiSimplex k} {b : MultiSimplex r} {w : MultiSimplex (k + r)}
    (f : a ⟶ (outerProj k r).obj w) (g : b ⟶ (innerProj k r).obj w) :
    (innerProj k r).map ((joinIndex k r).map (CategoryTheory.Prod.mkHom f g : (a, b) ⟶ _) ≫
      (joinSplitIso k r).hom.app w) = joinIndexInnerIso.hom.app (a, b) ≫ g := by
  have e : (innerProj k r).map ((joinSplitIso k r).hom.app w) =
      joinIndexInnerIso.hom.app ((split k r).obj w) := by
    funext i
    rw [joinSplitIso_hom_app]
    simp [joinIndexInnerIso, NatIso.pi', NatTrans.pi', eqToHom_map]
    rfl
  rw [Functor.map_comp, e]
  exact joinIndexInnerIso.hom.naturality (CategoryTheory.Prod.mkHom f g : (a, b) ⟶ _)

/-- The first block of a map between joins followed by one into a multi-simplex. -/
theorem outerProj_map_join_comp {a a' : MultiSimplex k} {b b' : MultiSimplex r}
    {w : MultiSimplex (k + r)} (f : a ⟶ a') (g : b ⟶ b') (u : a' ⟶ (outerProj k r).obj w)
    (v : b' ⟶ (innerProj k r).obj w) :
    (outerProj k r).map ((joinIndex k r).map (CategoryTheory.Prod.mkHom f g : (a, b) ⟶ (a', b')) ≫
      (joinIndex k r).map (CategoryTheory.Prod.mkHom u v : (a', b') ⟶ _) ≫
        (joinSplitIso k r).hom.app w) = joinIndexOuterIso.hom.app (a, b) ≫ f ≫ u := by
  rw [← Category.assoc, ← Functor.map_comp]
  exact outerProj_map_join _ _

/-- The last block of a map between joins followed by one into a multi-simplex. -/
theorem innerProj_map_join_comp {a a' : MultiSimplex k} {b b' : MultiSimplex r}
    {w : MultiSimplex (k + r)} (f : a ⟶ a') (g : b ⟶ b') (u : a' ⟶ (outerProj k r).obj w)
    (v : b' ⟶ (innerProj k r).obj w) :
    (innerProj k r).map ((joinIndex k r).map (CategoryTheory.Prod.mkHom f g : (a, b) ⟶ (a', b')) ≫
      (joinIndex k r).map (CategoryTheory.Prod.mkHom u v : (a', b') ⟶ _) ≫
        (joinSplitIso k r).hom.app w) = joinIndexInnerIso.hom.app (a, b) ≫ g ≫ v := by
  rw [← Category.assoc, ← Functor.map_comp]
  exact innerProj_map_join _ _

/-- The first block of a joined map into a multi-simplex. -/
theorem outerProj_map_joinOver {w : MultiSimplex (k + r)} (a : Over ((outerProj k r).obj w))
    (b : Over ((innerProj k r).obj w)) : (outerProj k r).map ((joinOver w).obj (a, b)).hom =
      joinIndexOuterIso.hom.app (a.left, b.left) ≫ a.hom :=
  outerProj_map_join a.hom b.hom

/-- The last block of a joined map into a multi-simplex. -/
theorem innerProj_map_joinOver {w : MultiSimplex (k + r)} (a : Over ((outerProj k r).obj w))
    (b : Over ((innerProj k r).obj w)) : (innerProj k r).map ((joinOver w).obj (a, b)).hom =
      joinIndexInnerIso.hom.app (a.left, b.left) ≫ b.hom :=
  innerProj_map_join a.hom b.hom

variable {w : MultiSimplex (k + r)} (hr : ∀ i, (w (Fin.natAdd k i)).len = 0)
  (ψ : one (k + r) ⟶ w)

/-- A cellular map into the first block with the given ends, beside the unit cell. -/
def trailingInclObj (ξ : BarIndex ((outerProj k r).map ψ : one k ⟶ (outerProj k r).obj w)) :
    BarIndex ψ :=
  ⟨⟨(joinOver w).obj
      (ξ.obj.obj, Over.mk ((innerProj k r).map ψ : one r ⟶ (innerProj k r).obj w))⟩,
    isCellular_of_blocks
      (Eq.mpr (congrArg IsCellular (outerProj_map_joinOver _ _))
        (isCellular_iso_comp (joinIndexOuterIso.app _) ξ.property.1))
      (isCellular_of_len_eq_zero (fun i ↦ hr i) _),
    hom_ext_blocks
      (((outerProj k r).map_comp _ _).trans ((congrArg (_ ≫ ·) (outerProj_map_joinOver _ _)).trans
        (((Category.assoc _ _ _).symm.trans (congrArg (· ≫ ξ.obj.obj.hom)
          (endsMap_comp (isActive_iso_hom (joinIndexOuterIso.app _))))).trans ξ.property.2)))
      (((innerProj k r).map_comp _ _).trans ((congrArg (_ ≫ ·) (innerProj_map_joinOver _ _)).trans
        (((Category.assoc _ _ _).symm.trans (congrArg (· ≫ (innerProj k r).map ψ)
          ((endsMap_comp (isActive_iso_hom (joinIndexInnerIso.app _))).trans endsMap_one))).trans
            (Category.id_comp _))))⟩

/-- The bar index of the first block, beside the unit cell in trailing indices of length zero, as
part of the bar index. -/
def trailingIncl :
    BarIndex ((outerProj k r).map ψ : one k ⟶ (outerProj k r).obj w) ⥤ BarIndex ψ where
  obj := trailingInclObj hr ψ
  map {ξ η} g := ObjectProperty.homMk ⟨(joinOver w).map
      ((g.hom.1, 𝟙 (Over.mk ((innerProj k r).map ψ : one r ⟶ (innerProj k r).obj w))) :
        (ξ.obj.obj, _) ⟶ (η.obj.obj, _)),
    isActive_of_blocks
      (by
        have h := joinIndexOuterIso.hom.naturality (X := (ξ.obj.obj.left, one r))
          (Y := (η.obj.obj.left, one r)) (CategoryTheory.Prod.mkHom g.hom.1.left (𝟙 _))
        exact ((Iso.eq_comp_inv (joinIndexOuterIso.app _)).2 h) ▸ isActive_comp
          (isActive_comp (isActive_iso_hom (joinIndexOuterIso.app _)) g.hom.2)
          (isActive_iso_hom (joinIndexOuterIso.app _).symm))
      (by
        have h := joinIndexInnerIso.hom.naturality (X := (ξ.obj.obj.left, one r))
          (Y := (η.obj.obj.left, one r)) (CategoryTheory.Prod.mkHom g.hom.1.left (𝟙 _))
        exact ((Iso.eq_comp_inv (joinIndexInnerIso.app _)).2 h) ▸ isActive_comp
          (isActive_comp (isActive_iso_hom (joinIndexInnerIso.app _)) fun _ ↦ ⟨rfl, rfl⟩)
          (isActive_iso_hom (joinIndexInnerIso.app _).symm))⟩
  map_id ξ := by
    refine ObjectProperty.hom_ext _ (InducedWideCategory.Hom.ext ?_)
    exact (joinOver w).map_id (ξ.obj.obj, _)
  map_comp {ξ η ζ} f g := by
    refine ObjectProperty.hom_ext _ (InducedWideCategory.Hom.ext ?_)
    refine (congrArg (joinOver w).map ?_).trans
      ((joinOver w).map_comp (X := (ξ.obj.obj, _)) (Y := (η.obj.obj, _)) (Z := (ζ.obj.obj, _))
        (f.hom.1, 𝟙 _) (g.hom.1, 𝟙 _))
    exact Prod.ext rfl (Category.comp_id _).symm

/-- The first block of an index of the bar construction. -/
def trailingProj (X : BarIndex ψ) :
    BarIndex ((outerProj k r).map ψ : one k ⟶ (outerProj k r).obj w) :=
  ⟨⟨(Over.post (outerProj k r)).obj X.obj.obj⟩, fun i ↦ X.property.1 (Fin.castAdd r i),
    ((outerProj k r).map_comp _ _).symm.trans (congrArg (outerProj k r).map X.property.2)⟩

/-- The map from the first block of an index, beside the unit cell, to the index. -/
def trailingCounit (X : BarIndex ψ) :
    (trailingIncl hr ψ).obj (trailingProj ψ X) ⟶ X :=
  ObjectProperty.homMk ⟨Over.homMk
    ((joinIndex k r).map (CategoryTheory.Prod.mkHom (𝟙 _)
      (endsMap ((innerProj k r).obj X.obj.obj.left)) : (_, one r) ⟶ (_, _)) ≫
        (joinSplitIso k r).hom.app X.obj.obj.left)
    (hom_ext_blocks
      (((outerProj k r).map_comp _ _).trans ((congrArg (· ≫ _) ((outerProj_map_join _ _).trans
        (Category.comp_id _))).trans (outerProj_map_joinOver ((Over.post (outerProj k r)).obj _)
          (Over.mk ((innerProj k r).map ψ : one r ⟶ (innerProj k r).obj w))).symm))
      (((innerProj k r).map_comp _ _).trans ((congrArg (· ≫ _) (innerProj_map_join _ _)).trans
        (((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (((innerProj k r).map_comp _ _).symm.trans
          (congrArg (innerProj k r).map X.property.2)))).trans
          (innerProj_map_joinOver ((Over.post (outerProj k r)).obj _)
            (Over.mk ((innerProj k r).map ψ : one r ⟶ (innerProj k r).obj w))).symm)))),
    isActive_of_blocks
      (Eq.mpr (congrArg IsActive ((outerProj_map_join _ _).trans (Category.comp_id _)))
        (isActive_iso_hom (joinIndexOuterIso.app _)))
      (Eq.mpr (congrArg IsActive (innerProj_map_join _ _))
        (isActive_comp (isActive_iso_hom (joinIndexInnerIso.app _)) fun _ ↦ ⟨rfl, rfl⟩))⟩

/-- A map out of a first block beside the unit cell factors uniquely through the counit. -/
theorem existsUnique_trailingLift {X : BarIndex ψ}
    {ξ : BarIndex ((outerProj k r).map ψ : one k ⟶ (outerProj k r).obj w)}
    (h : (trailingIncl hr ψ).obj ξ ⟶ X) :
    ∃! g : ξ ⟶ trailingProj ψ X, (trailingIncl hr ψ).map g ≫ trailingCounit hr ψ X = h := by
  let a : ξ.obj.obj.left ⟶ (outerProj k r).obj X.obj.obj.left :=
    (joinIndexOuterIso.app (ξ.obj.obj.left, one r)).inv ≫ (outerProj k r).map h.hom.1.left
  have key : ∀ g : ξ ⟶ trailingProj ψ X,
      (outerProj k r).map ((trailingIncl hr ψ).map g ≫ trailingCounit hr ψ X).hom.1.left =
        (joinIndexOuterIso.app (ξ.obj.obj.left, one r)).hom ≫ g.hom.1.left := fun g ↦
    (outerProj_map_join_comp _ _ _ _).trans (congrArg (_ ≫ ·) (Category.comp_id _))
  have ha : a ≫ (outerProj k r).map X.obj.obj.hom = ξ.obj.obj.hom :=
    (Category.assoc _ _ _).trans ((Iso.inv_comp_eq _).2
      (((outerProj k r).map_comp _ _).symm.trans
        ((congrArg (outerProj k r).map (Over.w h.hom.1)).trans (outerProj_map_joinOver _ _))))
  have hactive : IsActive a := isActive_comp (isActive_iso_hom (joinIndexOuterIso.app _).symm)
    fun i ↦ h.hom.2 (Fin.castAdd r i)
  refine ⟨ObjectProperty.homMk ⟨Over.homMk a ha, hactive⟩, ?_, fun g hg ↦ ?_⟩
  · refine ObjectProperty.hom_ext _ (InducedWideCategory.Hom.ext (Over.OverMorphism.ext
      (hom_ext_blocks ((key _).trans (Iso.hom_inv_id_assoc _ _)) ?_)))
    refine (innerProj_map_join_comp _ _ _ _).trans ?_
    refine (Iso.eq_inv_comp (joinIndexInnerIso.app (ξ.obj.obj.left, one r))).1 ?_
    refine (Category.id_comp _).trans (eq_endsMap ?_).symm
    exact isActive_comp (isActive_iso_hom (joinIndexInnerIso.app _).symm)
      fun i ↦ h.hom.2 (Fin.natAdd k i)
  · refine ObjectProperty.hom_ext _ (InducedWideCategory.Hom.ext (Over.OverMorphism.ext
      ((Iso.eq_inv_comp _).2 ?_)))
    exact (key g).symm.trans
      (congrArg (fun f : (trailingIncl hr ψ).obj ξ ⟶ X ↦ (outerProj k r).map f.hom.1.left) hg)

/-- The inclusion beside the unit cell is final on opposites. -/
theorem isWeakEquivalence_nerve_structuredArrow_trailingIncl (l : (BarIndex ψ)ᵒᵖ) :
    IsWeakEquivalence
      (terminal.from (nerve (StructuredArrow l (trailingIncl hr ψ).op))) := by
  let d : StructuredArrow l (trailingIncl hr ψ).op :=
    StructuredArrow.mk (Y := op (trailingProj ψ l.unop)) (trailingCounit hr ψ l.unop).op
  have huniq : ∀ (Y : StructuredArrow l (trailingIncl hr ψ).op) (f g : d ⟶ Y), f = g :=
    fun Y f g ↦ StructuredArrow.ext _ _ (Quiver.Hom.unop_inj
      ((existsUnique_trailingLift hr ψ Y.hom.unop).unique
        (congrArg Quiver.Hom.unop (StructuredArrow.w f))
        (congrArg Quiver.Hom.unop (StructuredArrow.w g))))
  refine isWeakEquivalence_terminalFrom_nerve_of_natTrans ((Functor.const _).obj d) d
    { app := fun Y ↦ StructuredArrow.homMk
        (existsUnique_trailingLift hr ψ Y.hom.unop).choose.op
        (congrArg Quiver.Hom.op (existsUnique_trailingLift hr ψ Y.hom.unop).choose_spec.1)
      naturality := fun _ _ _ ↦ huniq _ _ _ } (𝟙 _)

/-- A cylinder on the bar index with constant end is a colimit exactly when it is one on the bar
index of the first block. -/
theorem isColimitCylinder_trailingIncl_iff {X : SSet.{u}} [SSet.Quasicategory X]
    {c : SSet.uliftFunctor.{u, 0}.obj (nerve (BarIndex ψ)ᵒᵖ) ⊗ Δ[1] ⟶ X} {z : X _⦋0⦌}
    (hc : SSet.ι₁ ≫ c = SSet.const z) :
    SSet.IsColimitCylinder
      (SSet.uliftFunctor.{u, 0}.map (nerveMap (trailingIncl hr ψ).op) ▷ Δ[1] ≫ c) z ↔
      SSet.IsColimitCylinder c z :=
  SSet.IsColimitCylinder.precomp_iff hc _ fun H H' ↦
    SSet.coconeSpace_o.isColimitCocone_reindex_final _
      (isWeakEquivalence_nerve_structuredArrow_trailingIncl hr ψ) H H'

end Canon.MultiSimplex
