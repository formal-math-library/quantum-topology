import Canon.FusionFieldTheory.GradedVect.Proofs.LaxCoslice.JoinRestrict

/-!
# Maps into the total simplicial space from maps at the rectangles

An element of the triangle on a simplex is a map of the join of its two parts into the simplex. So
a natural family of values at the joins of all rectangles is one natural map into the total
simplicial space, which restricts on each rectangle to the value given there.

## Main definitions

* `FusionFieldTheory.Codiagonal.joinTranspose`: the map into the total simplicial space.

## Main results

* `FusionFieldTheory.Codiagonal.joinTranspose_joinRestrict`: it restricts to the given values.
* `FusionFieldTheory.Codiagonal.joinTranspose_restrict`: its restrictions.
* `FusionFieldTheory.Codiagonal.joinTranspose_diagramMap`, `comp_joinTranspose`: it is natural.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat
open CobordismLow.Local (Index corep part model Diagram)

noncomputable section

namespace FusionFieldTheory.Codiagonal

/-- The map out of a join of two maps, the second below the first. -/
def joinDesc {n a b : SimplexCategory} (f : a ⟶ n) (g : b ⟶ n) (h : IsBelow f g) :
    join a b ⟶ n :=
  SimplexCategory.Hom.mk
    ⟨fun k ↦ if hk : k.val ≤ b.len then g.toOrderHom ⟨k.val, by omega⟩
      else f.toOrderHom ⟨k.val - (b.len + 1), by
        have : k.val < b.len + a.len + 1 + 1 := k.isLt
        omega⟩, fun k l (hkl : k.val ≤ l.val) ↦ by
      dsimp only
      split_ifs with hk hl
      · exact g.toOrderHom.monotone hkl
      · exact h _ _
      · omega
      · exact f.toOrderHom.monotone
          (show k.val - (b.len + 1) ≤ l.val - (b.len + 1) by omega)⟩

/-- The map out of a join on the first simplex. -/
theorem inRight_joinDesc {n a b : SimplexCategory} (f : a ⟶ n) (g : b ⟶ n) (h : IsBelow f g) :
    inRight a b ≫ joinDesc f g h = f := by
  refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun j ↦ ?_))
  refine (dif_neg (by change ¬b.len + 1 + j.val ≤ b.len; omega)).trans ?_
  exact congrArg f.toOrderHom
    (Fin.ext (by change b.len + 1 + j.val - (b.len + 1) = j.val; omega))

/-- The map out of a join on the second simplex. -/
theorem inLeft_joinDesc {n a b : SimplexCategory} (f : a ⟶ n) (g : b ⟶ n) (h : IsBelow f g) :
    inLeft a b ≫ joinDesc f g h = g := by
  refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i ↦ ?_))
  exact dif_pos (show i.val ≤ b.len by have := i.isLt; omega)

/-- A map out of a square in its triangle is a map out of the index to that of its join. -/
def triangleJoin {x : SegalGamma × (Fin 1 → SimplexCategory)ᵒᵖ} {d : Index 2}
    (σ : planeFunctor.obj x ⟶ d)
    (h : CobordismLow.Local.face σ ∈ triangle x.1 (x.2.unop 0)) : x ⟶ joinIndex.obj d :=
  (σ.1, Quiver.Hom.op fun i ↦ match i with
    | 0 => joinDesc (σ.2.unop 0) (σ.2.unop 1) ((mem_triangle_iff σ).1 h))

/-- Maps to the index of a join agree when they agree on both of its parts. -/
theorem hom_joinIndex_ext {x : SegalGamma × (Fin 1 → SimplexCategory)ᵒᵖ} {d : Index 2}
    {u v : x ⟶ joinIndex.obj d} (h : u.1 = v.1)
    (h₀ : inRight _ _ ≫ u.2.unop 0 = inRight _ _ ≫ v.2.unop 0)
    (h₁ : inLeft _ _ ≫ u.2.unop 0 = inLeft _ _ ≫ v.2.unop 0) : u = v :=
  Prod.ext h (Quiver.Hom.unop_inj (funext fun i ↦ by
    fin_cases i
    exact join_hom_ext h₀ h₁))

/-- The first part of a map out of a square in its triangle. -/
theorem inRight_triangleJoin {x : SegalGamma × (Fin 1 → SimplexCategory)ᵒᵖ} {d : Index 2}
    (σ : planeFunctor.obj x ⟶ d)
    (h : CobordismLow.Local.face σ ∈ triangle x.1 (x.2.unop 0)) :
    inRight (d.2.unop 0) (d.2.unop 1) ≫ (triangleJoin σ h).2.unop 0 = σ.2.unop 0 :=
  inRight_joinDesc _ _ ((mem_triangle_iff σ).1 h)

/-- The second part of a map out of a square in its triangle. -/
theorem inLeft_triangleJoin {x : SegalGamma × (Fin 1 → SimplexCategory)ᵒᵖ} {d : Index 2}
    (σ : planeFunctor.obj x ⟶ d)
    (h : CobordismLow.Local.face σ ∈ triangle x.1 (x.2.unop 0)) :
    inLeft (d.2.unop 0) (d.2.unop 1) ≫ (triangleJoin σ h).2.unop 0 = σ.2.unop 1 :=
  inLeft_joinDesc _ _ ((mem_triangle_iff σ).1 h)

/-- The index of the join is natural in the map out of the square. -/
theorem triangleJoin_comp {x : SegalGamma × (Fin 1 → SimplexCategory)ᵒᵖ} {d d' : Index 2}
    (σ : planeFunctor.obj x ⟶ d) (h : CobordismLow.Local.face σ ∈ triangle x.1 (x.2.unop 0))
    (a : d ⟶ d') (h' : CobordismLow.Local.face (σ ≫ a) ∈ triangle x.1 (x.2.unop 0)) :
    triangleJoin (σ ≫ a) h' = triangleJoin σ h ≫ joinIndex.map a := by
  refine hom_joinIndex_ext rfl ((inRight_triangleJoin _ _).trans ?_)
    ((inLeft_triangleJoin _ _).trans ?_)
  · exact ((inRight_joinMap_assoc (a.2.unop 0) (a.2.unop 1) ((triangleJoin σ h).2.unop 0)).trans
      (congrArg (_ ≫ ·) (inRight_triangleJoin σ h))).symm
  · exact ((inLeft_joinMap_assoc (a.2.unop 0) (a.2.unop 1) ((triangleJoin σ h).2.unop 0)).trans
      (congrArg (_ ≫ ·) (inLeft_triangleJoin σ h))).symm

/-- The index of the join is natural in the simplex of the square. -/
theorem comp_triangleJoin {x y : SegalGamma × (Fin 1 → SimplexCategory)ᵒᵖ} (u : x ⟶ y)
    {d : Index 2} (σ : planeFunctor.obj y ⟶ d)
    (h : CobordismLow.Local.face σ ∈ triangle y.1 (y.2.unop 0))
    (h' : CobordismLow.Local.face (planeFunctor.map u ≫ σ) ∈ triangle x.1 (x.2.unop 0)) :
    triangleJoin (planeFunctor.map u ≫ σ) h' = u ≫ triangleJoin σ h := by
  refine hom_joinIndex_ext rfl ((inRight_triangleJoin _ _).trans ?_)
    ((inLeft_triangleJoin _ _).trans ?_)
  · exact ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ u.2.unop 0) (inRight_triangleJoin σ h))).symm
  · exact ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ u.2.unop 0) (inLeft_triangleJoin σ h))).symm

/-- The two sides of a join give the identity of its index. -/
theorem triangleJoin_joinSides (d : Index 2)
    (h : CobordismLow.Local.face (joinSides d ≫ 𝟙 d) ∈
      triangle (joinIndex.obj d).1 ((joinIndex.obj d).2.unop 0)) :
    triangleJoin (joinSides d ≫ 𝟙 d) h = 𝟙 (joinIndex.obj d) := by
  refine hom_joinIndex_ext (Category.comp_id _) ((inRight_triangleJoin _ _).trans ?_)
    ((inLeft_triangleJoin _ _).trans ?_)
  · exact (Category.id_comp (inRight (d.2.unop 0) (d.2.unop 1))).trans
      (Category.comp_id (inRight (d.2.unop 0) (d.2.unop 1))).symm
  · exact (Category.id_comp (inLeft (d.2.unop 0) (d.2.unop 1))).trans
      (Category.comp_id (inLeft (d.2.unop 0) (d.2.unop 1))).symm

variable {F : SegalGamma × (Fin 1 → SimplexCategory)ᵒᵖ ⥤ SSet.{0}} {Y : Diagram 2}
  (Ψ : joinIndex ⋙ F ⟶ Y)

/-- The values on a triangle of a family of values at joins. -/
def transposeAt (x : SegalGamma × (Fin 1 → SimplexCategory)ᵒᵖ) :
    shapeObj x ⋙ tensorRight (F.obj x) ⟶ Y where
  app e :=
    { app := fun l ↦ ↾fun z ↦
        (Ψ.app e).app l ((F.map (triangleJoin z.1.1 z.1.2)).app l z.2)
      naturality := fun l l' t ↦ by
        ext ⟨z, y⟩
        exact (congrArg ((Ψ.app e).app l') (NatTrans.naturality_apply
          (F.map (triangleJoin z.1 z.2)) t y)).trans (NatTrans.naturality_apply (Ψ.app e) t _) }
  naturality e e' a := by
    apply SSet.hom_ext
    intro l
    ext ⟨z, y⟩
    refine Eq.trans (congrArg ((Ψ.app e').app l) ?_)
      (ConcreteCategory.congr_hom (NatTrans.congr_app (Ψ.naturality a) l) _)
    exact (congrArg (fun v ↦ (F.map v).app l y)
      (triangleJoin_comp z.1 z.2 a _)).trans (ConcreteCategory.congr_hom
        (NatTrans.congr_app (F.map_comp _ _) l) y)

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2} (Φ : joinIndex ⋙ F ⟶ model C)

/-- **A family of values at the joins, as a map into the total simplicial space.** -/
def joinTranspose : F ⟶ diagram C where
  app x := Canon.mapSpace.homEquiv.symm (transposeAt Φ x)
  naturality x y u := by
    refine Canon.mapSpace.homEquiv.injective (((Canon.mapSpace.homEquiv_comp (F.map u) _).trans
      (congrArg (_ ≫ ·) (Equiv.apply_symm_apply _ _))).trans (Eq.trans ?_
        ((Canon.mapSpace.homEquiv_precomp (shapeMap u) _).trans
          (congrArg (_ ≫ ·) (Equiv.apply_symm_apply _ _))).symm))
    refine NatTrans.ext (funext fun e ↦ ?_)
    apply SSet.hom_ext
    intro l
    ext ⟨z, w⟩
    refine congrArg ((Φ.app e).app l) ?_
    exact ((congrArg (fun v ↦ (F.map v).app l w) (comp_triangleJoin u z.1 z.2 _)).trans
      (ConcreteCategory.congr_hom (NatTrans.congr_app (F.map_comp _ _) l) w)).symm

/-- **It restricts on each rectangle to the value given there.** -/
theorem joinTranspose_joinRestrict :
    Functor.whiskerLeft joinIndex (joinTranspose Φ) ≫ joinRestrict C = Φ := by
  refine NatTrans.ext (funext fun d ↦ ?_)
  apply SSet.hom_ext
  intro l
  ext y
  refine congrArg ((Φ.app d).app l) ?_
  refine (congrArg₂ (fun (v : joinIndex.obj d ⟶ joinIndex.obj d) w ↦ (F.map v).app l w)
    (triangleJoin_joinSides d _) ?_).trans (ConcreteCategory.congr_hom
      (NatTrans.congr_app (F.map_id _) l) y)
  exact ConcreteCategory.congr_hom ((F.obj (joinIndex.obj d)).map_id l) y

/-- Restricted to any rectangle of a triangle it is the value at the join of that rectangle. -/
theorem joinTranspose_restrict (r : ℕ) {n a b : SimplexCategory} (f : a ⟶ n) (g : b ⟶ n)
    (h : IsBelow f g) :
    (joinTranspose Φ).app (lineIndex r n) ≫ restrict C r f g h =
      F.map (triangleJoin (x := lineIndex r n)
          (CobordismLow.Local.vertexIndex r (planeHom f g))
          ((mem_triangle_iff _).2 fun _ _ ↦ h _ _)) ≫
        Φ.app (Index.mk r (pairIndex a b)) := by
  apply SSet.hom_ext
  intro l
  ext y
  refine congrArg ((Φ.app _).app l) ?_
  refine congrArg₂ (fun (v : lineIndex r n ⟶ _) w ↦ (F.map v).app l w) ?_ ?_
  · congr 1
    exact Category.comp_id (CobordismLow.Local.vertexIndex r (planeHom f g))
  · exact ConcreteCategory.congr_hom ((F.obj (lineIndex r n)).map_id l) y

/-- The transpose is natural in the values. -/
theorem joinTranspose_diagramMap {C' : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2} (α : C ⟶ C') :
    joinTranspose Φ ≫ diagramMap α = joinTranspose (Φ ≫ modelMap α) := by
  refine NatTrans.ext (funext fun x ↦ SSet.hom_ext fun l ↦ ConcreteCategory.hom_ext _ _ fun y ↦ ?_)
  rfl

/-- The transpose is natural in the diagram of parameters. -/
theorem comp_joinTranspose {F' : SegalGamma × (Fin 1 → SimplexCategory)ᵒᵖ ⥤ SSet.{0}}
    (g : F' ⟶ F) : g ≫ joinTranspose Φ = joinTranspose (Functor.whiskerLeft joinIndex g ≫ Φ) := by
  refine NatTrans.ext (funext fun x ↦ Canon.mapSpace.homEquiv.injective
    (((Canon.mapSpace.homEquiv_comp (g.app x) _).trans
      (congrArg (_ ≫ ·) (Equiv.apply_symm_apply _ _))).trans
        (Eq.trans ?_ (Equiv.apply_symm_apply _ _).symm)))
  refine NatTrans.ext (funext fun e ↦ ?_)
  apply SSet.hom_ext
  intro l
  ext ⟨z, w⟩
  exact congrArg ((Φ.app e).app l) (ConcreteCategory.congr_hom
    (NatTrans.congr_app (g.naturality (triangleJoin z.1 z.2)) l) w).symm

end FusionFieldTheory.Codiagonal
