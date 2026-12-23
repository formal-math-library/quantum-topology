import Canon.Bridge.Proofs.HigherCat.PointedMorita.Formal.HoPoint
import Canon.CobordismLurie.FirstHoCat
import Canon.CobordismLurie.HomotopyBicategory.Diagram
import Canon.CobordismLurie.HomotopyBicategory.Proofs.FibreRows

/-!
# The category of objects and classes of arrows on the points of the zero slice

The category `FirstHoCat Y` is the homotopy category, on points, of the simplicial space
`Y.zeroSlice`, naturally in maps. A map of that simplicial space into another Segal space thus
gives a functor into its homotopy category on points.

## Main definitions and results

* `CobordismLurie.FirstHoCat.toPoints`, `isEquivalence_toPoints`, `map_comp_toPoints`
* `CobordismLurie.FirstHoCat.toHoPoint`, `map_comp_toHoPoint`: with a map out of the zero slice.
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory HigherCat
  HigherCat.NUpleSimplicialSpace

namespace CobordismLurie

variable {n : ℕ}

/-- The objects of an (n+1)-uple simplicial space are the points of level `0` of its zero
slice. -/
theorem bijective_objZero (Y : NUpleSimplicialSpace.{u} (n + 1)) :
    Function.Bijective Y.objZero := by
  let g : zeroIndex (n + 1) ⟶ (consFunctor n).obj (⦋0⦌, zeroIndex n) :=
    fun i => Fin.cases (𝟙 _) (fun _ => 𝟙 _) i
  let t := toZero ((consFunctor n).obj (⦋0⦌, zeroIndex n))
  have h₁ : Y.map g.op ≫ Y.map t.op = 𝟙 _ := by
    rw [← Y.map_comp, ← op_comp, show t ≫ g = 𝟙 _ from funext (Fin.cases
      (Subsingleton.elim (α := ⦋0⦌ ⟶ ⦋0⦌) _ _)
      fun i => Subsingleton.elim (α := ⦋0⦌ ⟶ ⦋0⦌) _ _), op_id, Y.map_id]
  have h₂ : Y.map t.op ≫ Y.map g.op = 𝟙 _ := by
    rw [← Y.map_comp, ← op_comp, hom_zeroIndex_ext (g ≫ t) (𝟙 _), op_id, Y.map_id]
  exact Function.bijective_iff_has_inverse.2 ⟨(Y.map g.op).app (op ⦋0⦌),
    fun x => congrArg (fun φ => φ.app (op ⦋0⦌) x) h₂,
    fun z => congrArg (fun φ => φ.app (op ⦋0⦌) z) h₁⟩

/-- A map on spaces of arrows with the components of the map of a map of simplicial spaces, for
any names of the images of the ends, sends a class to the image of its arrow. -/
theorem hoArrow_map_eq {Z Z' : SimplicialObject SSet.{u}} (ψ : Z ⟶ Z')
    {x y : (Z _⦋0⦌) _⦋0⦌} {x' y' : (Z' _⦋0⦌) _⦋0⦌}
    (hx : (ψ.app (op ⦋0⦌)).app (op ⦋0⦌) x = x') (hy : (ψ.app (op ⦋0⦌)).app (op ⦋0⦌) y = y')
    (hf : lift (Z.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
        (Z.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op) ≫ (ψ.app (op ⦋0⦌) ⊗ₘ ψ.app (op ⦋0⦌)) =
      ψ.app (op ⦋1⦌) ≫ lift (Z'.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
        (Z'.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op))
    (hg : lift (SSet.const x) (SSet.const y) ≫ (ψ.app (op ⦋0⦌) ⊗ₘ ψ.app (op ⦋0⦌)) =
      𝟙 Δ[0] ≫ lift (SSet.const x') (SSet.const y'))
    (M : mapSpace Z x y ⟶ mapSpace Z' x' y')
    (hM : M = hoPullback.map (ψ.app (op ⦋1⦌)) (𝟙 Δ[0]) (ψ.app (op ⦋0⦌) ⊗ₘ ψ.app (op ⦋0⦌)) hf hg)
    (c : SSet.π₀ (mapSpace Z x y)) :
    (⟨x', y', SSet.mapπ₀ M c⟩ : HoArrow Z') = HoArrow.map ψ (⟨x, y, c⟩ : HoArrow Z) := by
  subst hx hy hM
  rfl

namespace FirstHoCat

variable {Y Y' : NUpleSimplicialSpace.{u} (n + 1)} {h : IsSegalSpace Y.zeroSlice}
  {h' : IsSegalSpace Y'.zeroSlice}

/-- The objects and classes of arrows as points and classes of arrows of the zero slice. -/
noncomputable def toPoints : FirstHoCat Y h ⥤ HoPoint h where
  obj a := ⟨Y.objZero a.obj⟩
  map u := u
  map_id _ := rfl
  map_comp u v := (HoPoint.composite_eq h (isComposite_comp u v)).symm

/-- The category of objects and classes of arrows is the homotopy category of the zero slice on
its points. -/
theorem isEquivalence_toPoints : (toPoints (Y := Y) (h := h)).IsEquivalence where
  faithful := ⟨fun e => e⟩
  full := ⟨fun u => ⟨u, rfl⟩⟩
  essSurj := ⟨fun p => by
    obtain ⟨x, hx⟩ := (bijective_objZero Y).2 p.point
    exact ⟨⟨x⟩, ⟨eqToIso (congrArg (fun z => (⟨z⟩ : HoPoint h)) hx)⟩⟩⟩

/-- The comparison with the zero slice is natural. -/
theorem map_comp_toPoints (φ : Y ⟶ Y') :
    FirstHoCat.map (h := h) (h' := h') φ ⋙ toPoints =
      toPoints ⋙ HoPoint.map ((firstRowFunctor n).map φ) := by
  have e : ∀ x : Y.Obj,
      (((firstRowFunctor n).map φ).app (op ⦋0⦌)).app (op ⦋0⦌) (Y.objZero x) =
        Y'.objZero (objMap φ x) := fun x =>
    congrArg (fun t => t.app (op ⦋0⦌) x)
      (φ.naturality (toZero ((consFunctor n).obj (⦋0⦌, zeroIndex n))).op)
  refine HoPoint.functor_ext (fun a => congrArg HoPoint.mk (e a.obj).symm) fun {a b} u => ?_
  exact hoArrow_map_eq ((firstRowFunctor n).map φ) (e a.obj) (e b.obj)
    (by rw [lift_map, comp_lift, ← ((firstRowFunctor n).map φ).naturality,
      ← ((firstRowFunctor n).map φ).naturality])
    ((lift_map _ _ _ _).trans ((congrArg₂ lift
      ((SSet.const_comp _ _).trans (congrArg SSet.const (e a.obj)))
      ((SSet.const_comp _ _).trans (congrArg SSet.const (e b.obj)))).trans
        (Category.id_comp _).symm))
    (arrowMap φ a.obj b.obj) rfl u

variable {Z Z' : SimplicialObject SSet.{u}} {hZ : IsSegalSpace Z} {hZ' : IsSegalSpace Z'}

/-- The functor to the homotopy category of a Segal space given by a map out of the zero
slice. -/
noncomputable def toHoPoint (Φ : Y.zeroSlice ⟶ Z) : FirstHoCat Y h ⥤ HoPoint hZ :=
  toPoints ⋙ HoPoint.map Φ

/-- The functor given by a map out of the zero slice is natural. -/
theorem map_comp_toHoPoint (φ : Y ⟶ Y') (Φ : Y.zeroSlice ⟶ Z) (Φ' : Y'.zeroSlice ⟶ Z')
    (θ : Z ⟶ Z') (e : (firstRowFunctor n).map φ ≫ Φ' = Φ ≫ θ) :
    FirstHoCat.map (h := h) (h' := h') φ ⋙ toHoPoint (hZ := hZ') Φ' =
      toHoPoint (hZ := hZ) Φ ⋙ HoPoint.map θ := by
  calc FirstHoCat.map φ ⋙ toHoPoint Φ'
      = (FirstHoCat.map (h := h) (h' := h') φ ⋙ toPoints) ⋙ HoPoint.map Φ' := rfl
    _ = (toPoints ⋙ HoPoint.map ((firstRowFunctor n).map φ)) ⋙ HoPoint.map Φ' :=
      congrArg (· ⋙ HoPoint.map Φ') (map_comp_toPoints φ)
    _ = toPoints ⋙ HoPoint.map (hZ := h) (hZ' := hZ') ((firstRowFunctor n).map φ ≫ Φ') :=
      congrArg (toPoints ⋙ ·) (HoPoint.map_comp (hZ := h) (hZ' := h') (hZ'' := hZ') _ Φ').symm
    _ = toPoints ⋙ HoPoint.map (hZ := h) (hZ' := hZ') (Φ ≫ θ) :=
      congrArg (fun t => toPoints (h := h) ⋙ HoPoint.map (hZ := h) (hZ' := hZ') t) e
    _ = toPoints ⋙ HoPoint.map (hZ := h) (hZ' := hZ) Φ ⋙ HoPoint.map θ :=
      congrArg (toPoints ⋙ ·) (HoPoint.map_comp (hZ := h) (hZ' := hZ) (hZ'' := hZ') Φ θ)
    _ = toHoPoint Φ ⋙ HoPoint.map θ := rfl

end FirstHoCat

end CobordismLurie
