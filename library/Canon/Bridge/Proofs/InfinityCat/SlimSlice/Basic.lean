import Canon.InfinityCat.AltSlice
import Canon.Lemmas.InfinityCat.SliceLifting
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.RelativeJoin.Fill

/-!
# The slim slice under a diagram and its collapse to the fat slice

For a diagram `p : K ⟶ Y` an `n`-simplex of the slim slice is a natural family of simplices of
`Y` of dimension `a + n + 1`, one for every `a`-simplex of `K`, which is `p` on the first `a + 1`
vertices and one fixed `n`-simplex on the last `n + 1` ones.  These are the maps `K ⋆ Δ[n] ⟶ Y`
that restrict to `p`.  Composition with the collapse of `(K ⊗ Δ[n]) ⊗ Δ[1]` onto the join maps
the slim slice to the alternative slice.

## Main definitions

* `InfinityCat.slimSlice p`: the slim slice.
* `InfinityCat.slimSlice.collapseMap p`: its map to `InfinityCat.altSlice p`.

See more: Lurie, *Higher topos theory*, Proposition 4.2.1.2.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

open Canon.RelativeJoin

/-- The join of a fixed simplex with a monotone map on the right. -/
def joinMapRight (a : SimplexCategory) {m n : ℕ} (θ : (⦋m⦌ : SimplexCategory) ⟶ ⦋n⦌) :
    joinObj m a ⟶ joinObj n a :=
  SimplexCategory.Hom.mk
    ⟨fun k ↦ if h : (k : ℕ) < a.len + 1 then left ⟨k, h⟩
      else right (θ.toOrderHom ⟨k - (a.len + 1), by
        have : (k : ℕ) < a.len + m + 1 + 1 := k.isLt
        simp only [SimplexCategory.len_mk]
        omega⟩), fun x y hxy ↦ by
      have hxy' : (x : ℕ) ≤ y := hxy
      dsimp only
      split_ifs with hx hy
      · exact left_le_left (Fin.mk_le_mk.2 hxy')
      · exact left_le_right _ _
      · omega
      · exact right_le_right (θ.toOrderHom.monotone (Fin.mk_le_mk.2 (by omega)))⟩

variable {a b : SimplexCategory} {l m n : ℕ} (θ : (⦋m⦌ : SimplexCategory) ⟶ ⦋n⦌)

/-- The join with a map on the right keeps the vertices on the left. -/
theorem joinMapRight_left (i : Fin (a.len + 1)) :
    (joinMapRight a θ).toOrderHom (left i) = left i :=
  dif_pos i.isLt

/-- The join with a map on the right applies it to the vertices on the right. -/
theorem joinMapRight_right (j : Fin (m + 1)) :
    (joinMapRight a θ).toOrderHom (right j) = right (θ.toOrderHom j) := by
  refine (dif_neg (by simp only [right]; omega)).trans (congrArg right (congrArg θ.toOrderHom (Fin.ext ?_)))
  simp [right]

/-- Two maps out of a join agree if they do on both parts. -/
theorem joinObj_hom_ext {f g : joinObj m a ⟶ b}
    (hl : ∀ i, f.toOrderHom (left i) = g.toOrderHom (left i))
    (hr : ∀ j, f.toOrderHom (right j) = g.toOrderHom (right j)) : f = g :=
  Canon.RelativeJoin.hom_ext fun k ↦ by
    obtain ⟨i, rfl⟩ | ⟨i, rfl⟩ := exists_left_or_right (m := a.len) (n := m) k
    exacts [hl i, hr i]

/-- The join with the identity on the right is the identity. -/
theorem joinMapRight_id (a : SimplexCategory) (n : ℕ) :
    joinMapRight a (𝟙 ⦋n⦌) = 𝟙 (joinObj n a) :=
  joinObj_hom_ext (joinMapRight_left _) (joinMapRight_right _)

/-- The join with a composite on the right is the composite of the joins. -/
theorem joinMapRight_comp (φ : (⦋l⦌ : SimplexCategory) ⟶ ⦋m⦌) :
    joinMapRight a (φ ≫ θ) = joinMapRight a φ ≫ joinMapRight a θ :=
  joinObj_hom_ext
    (fun i ↦ (joinMapRight_left _ i).trans
      ((congrArg (joinMapRight a θ).toOrderHom (joinMapRight_left φ i)).trans
        (joinMapRight_left θ i)).symm)
    (fun j ↦ (joinMapRight_right _ j).trans
      ((congrArg (joinMapRight a θ).toOrderHom (joinMapRight_right φ j)).trans
        (joinMapRight_right θ _)).symm)

/-- Joins with maps on the two sides commute. -/
theorem joinMapRight_joinMap (f : a ⟶ b) :
    joinMap m f ≫ joinMapRight b θ = joinMapRight a θ ≫ joinMap n f :=
  joinObj_hom_ext
    (fun i ↦ by
      show (joinMapRight b θ).toOrderHom (joinFun f (left i)) =
        joinFun f ((joinMapRight a θ).toOrderHom (left i))
      rw [joinFun_left, joinMapRight_left, joinMapRight_left, joinFun_left])
    (fun j ↦ by
      show (joinMapRight b θ).toOrderHom (joinFun f (right j)) =
        joinFun f ((joinMapRight a θ).toOrderHom (right j))
      rw [joinFun_right, joinMapRight_right, joinMapRight_right, joinFun_right])

/-- The inclusion of the left part is compatible with maps on the right. -/
theorem leftIncl_joinMapRight : leftIncl m a ≫ joinMapRight a θ = leftIncl n a :=
  Canon.RelativeJoin.hom_ext (joinMapRight_left θ)

/-- The inclusion of the right part is compatible with maps on the right. -/
theorem rightIncl_joinMapRight : rightIncl m a ≫ joinMapRight a θ = θ ≫ rightIncl n a :=
  Canon.RelativeJoin.hom_ext (joinMapRight_right θ)

/-- The collapse of a cylinder onto a join is compatible with maps on the right. -/
theorem collapse_joinMapRight (s : a ⟶ ⦋m⦌) (t : a ⟶ ⦋1⦌) :
    collapse s t ≫ joinMapRight a θ = collapse (s ≫ θ) t :=
  Canon.RelativeJoin.hom_ext fun i ↦ by
    show (joinMapRight a θ).toOrderHom
      (if t.toOrderHom i = 0 then left i else right (s.toOrderHom i)) =
        if t.toOrderHom i = 0 then left i else right (θ.toOrderHom (s.toOrderHom i))
    split_ifs
    exacts [joinMapRight_left θ i, joinMapRight_right θ _]

variable {K Y : SSet.{u}}

/-- A natural family on joins with `⦋n⦌`, restricted along a map on the right. -/
def restrictRight (h : K ⟶ joinShift n Y) : K ⟶ joinShift m Y where
  app a := ↾fun κ ↦ Y.map (joinMapRight a.unop θ).op (h.app a κ)
  naturality a b g := ConcreteCategory.hom_ext _ _ fun κ ↦ by
    show Y.map (joinMapRight b.unop θ).op (h.app b (K.map g κ)) =
      Y.map (joinMap m g.unop).op (Y.map (joinMapRight a.unop θ).op (h.app a κ))
    rw [NatTrans.naturality_apply h g κ]
    refine (Y.map_comp_apply _ _ _).symm.trans (Eq.trans ?_ (Y.map_comp_apply _ _ _))
    exact congrArg (fun f ↦ Y.map f (h.app a κ))
      (congrArg Quiver.Hom.op (joinMapRight_joinMap θ g.unop).symm)

/-- The value of the restriction along a map on the right. -/
theorem restrictRight_app (h : K ⟶ joinShift n Y) (a : SimplexCategoryᵒᵖ) (κ : K.obj a) :
    (restrictRight θ h).app a κ = Y.map (joinMapRight a.unop θ).op (h.app a κ) :=
  rfl

/-- Restriction along the identity on the right. -/
theorem restrictRight_id (h : K ⟶ joinShift n Y) : restrictRight (𝟙 ⦋n⦌) h = h :=
  SSet.hom_ext fun a ↦ ConcreteCategory.hom_ext _ _ fun κ ↦ by
    rw [restrictRight_app, joinMapRight_id]
    exact Y.map_id_apply _ _

/-- Restriction along a composite on the right. -/
theorem restrictRight_comp (φ : (⦋l⦌ : SimplexCategory) ⟶ ⦋m⦌) (h : K ⟶ joinShift n Y) :
    restrictRight (φ ≫ θ) h = restrictRight φ (restrictRight θ h) :=
  SSet.hom_ext fun a ↦ ConcreteCategory.hom_ext _ _ fun κ ↦ by
    rw [restrictRight_app, joinMapRight_comp, op_comp]
    exact Y.map_comp_apply _ _ _

/-- A natural family on joins with `⦋n⦌` and a simplex of dimension `n` form a simplex of the slim
slice under `p` if the family is `p` on the left and the simplex on the right. -/
def IsSlimSimplex (p : K ⟶ Y) (n : ℕ) (hv : (K ⟶ joinShift n Y) × Y.obj (op ⦋n⦌)) : Prop :=
  ∀ (a : SimplexCategoryᵒᵖ) (κ : K.obj a),
    Y.map (leftIncl n a.unop).op (hv.1.app a κ) = p.app a κ ∧
      Y.map (rightIncl n a.unop).op (hv.1.app a κ) = hv.2

/-- Restricting a simplex of the slim slice along a map on the right gives one. -/
theorem IsSlimSimplex.restrict {p : K ⟶ Y} {hv : (K ⟶ joinShift n Y) × Y.obj (op ⦋n⦌)}
    (h : IsSlimSimplex p n hv) :
    IsSlimSimplex p m (restrictRight θ hv.1, Y.map θ.op hv.2) := fun a κ ↦ by
  refine ⟨?_, ?_⟩
  · rw [restrictRight_app, ← (h a κ).1]
    refine (Y.map_comp_apply _ _ _).symm.trans ?_
    exact congrArg (fun f ↦ Y.map f (hv.1.app a κ))
      (congrArg Quiver.Hom.op (leftIncl_joinMapRight θ))
  · rw [restrictRight_app, ← (h a κ).2]
    refine (Y.map_comp_apply _ _ _).symm.trans (Eq.trans ?_ (Y.map_comp_apply _ _ _))
    exact congrArg (fun f ↦ Y.map f (hv.1.app a κ))
      (congrArg Quiver.Hom.op (rightIncl_joinMapRight θ))

/-- The slim slice under a diagram: the maps out of the joins of its shape with simplices that
restrict to it. -/
noncomputable def slimSlice (p : K ⟶ Y) : SSet.{u} where
  obj n := { hv : (K ⟶ joinShift n.unop.len Y) × Y.obj (op ⦋n.unop.len⦌) //
    IsSlimSimplex p n.unop.len hv }
  map φ := ↾fun x ↦ ⟨(restrictRight φ.unop x.1.1, Y.map φ.unop.op x.1.2), x.2.restrict φ.unop⟩
  map_id _ := ConcreteCategory.hom_ext _ _ fun x ↦ Subtype.ext
    (Prod.ext (restrictRight_id x.1.1) (Y.map_id_apply _ _))
  map_comp φ ψ := ConcreteCategory.hom_ext _ _ fun x ↦ Subtype.ext
    (Prod.ext (restrictRight_comp φ.unop ψ.unop x.1.1) (Y.map_comp_apply _ _ _))

namespace slimSlice

variable {p : K ⟶ Y}

/-- The family of a simplex of the slim slice. -/
abbrev family (x : (slimSlice p) _⦋n⦌) : K ⟶ joinShift n Y := x.1.1

/-- The last vertices of a simplex of the slim slice. -/
abbrev apex (x : (slimSlice p) _⦋n⦌) : Y _⦋n⦌ := x.1.2

/-- The family of a simplex of the slim slice is the diagram on the left. -/
theorem family_left (x : (slimSlice p) _⦋n⦌) (a : SimplexCategoryᵒᵖ) (κ : K.obj a) :
    Y.map (leftIncl n a.unop).op ((family x).app a κ) = p.app a κ :=
  (x.2 a κ).1

/-- The family of a simplex of the slim slice is the apex on the right. -/
theorem family_right (x : (slimSlice p) _⦋n⦌) (a : SimplexCategoryᵒᵖ) (κ : K.obj a) :
    Y.map (rightIncl n a.unop).op ((family x).app a κ) = apex x :=
  (x.2 a κ).2

/-- The value of the cylinder of a simplex of the slim slice. -/
noncomputable def cylinderMap (x : (slimSlice p) _⦋n⦌) :
    (K ⊗ Δ[n]) ⊗ Δ[1] ⟶ Y where
  app a := ↾fun q ↦ Y.map (collapse (n := n) (stdSimplex.objEquiv q.1.2)
    (stdSimplex.objEquiv q.2)).op ((family x).app a q.1.1)
  naturality a b g := ConcreteCategory.hom_ext _ _ fun q ↦ by
    show Y.map (collapse (g.unop ≫ stdSimplex.objEquiv q.1.2) (g.unop ≫ stdSimplex.objEquiv q.2)).op
        ((family x).app b (K.map g q.1.1)) =
      Y.map g (Y.map (collapse _ _).op ((family x).app a q.1.1))
    rw [NatTrans.naturality_apply (family x) g q.1.1]
    refine (Y.map_comp_apply _ _ _).symm.trans (Eq.trans ?_ (Y.map_comp_apply _ _ _))
    exact congrArg (fun θ ↦ Y.map θ ((family x).app a q.1.1))
      (congrArg Quiver.Hom.op (collapse_naturality g.unop _ _))

/-- The cylinder of a simplex of the slim slice on a simplex. -/
theorem cylinderMap_app (x : (slimSlice p) _⦋n⦌) {a : SimplexCategory} (κ : K.obj (op a))
    (s : a ⟶ ⦋n⦌) (t : a ⟶ ⦋1⦌) :
    (cylinderMap x).app (op a) ((κ, stdSimplex.objEquiv.symm s), stdSimplex.objEquiv.symm t) =
      Y.map (collapse s t).op ((family x).app (op a) κ) := by
  show Y.map (collapse (stdSimplex.objEquiv.{u} (stdSimplex.objEquiv.symm s))
    (stdSimplex.objEquiv.{u} (stdSimplex.objEquiv.symm t))).op _ = _
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]

/-- The cylinder of a simplex of the slim slice starts at the diagram. -/
theorem ι₀_cylinderMap (x : (slimSlice p) _⦋n⦌) : ι₀ ≫ cylinderMap x = fst K _ ≫ p :=
  SSet.hom_ext fun a ↦ ConcreteCategory.hom_ext _ _ fun q ↦ by
    refine Eq.trans ?_ (family_left x a q.1)
    refine congrArg (fun f ↦ Y.map f ((family x).app a q.1)) (congrArg Quiver.Hom.op ?_)
    refine Canon.RelativeJoin.hom_ext fun i ↦ ?_
    show (if (0 : Fin 2) = 0 then left i
      else right ((stdSimplex.objEquiv q.2).toOrderHom i)) = left i
    exact if_pos rfl

/-- The cylinder of a simplex of the slim slice ends at its apex. -/
theorem ι₁_cylinderMap (x : (slimSlice p) _⦋n⦌) :
    ι₁ ≫ cylinderMap x = snd K _ ≫ SSet.yonedaEquiv.symm (apex x) :=
  SSet.hom_ext fun a ↦ ConcreteCategory.hom_ext _ _ fun q ↦ by
    refine Eq.trans ?_ (congrArg (Y.map (stdSimplex.objEquiv q.2).op) (family_right x a q.1))
    refine Eq.trans ?_ (Y.map_comp_apply _ _ _)
    refine congrArg (fun f ↦ Y.map f ((family x).app a q.1)) (congrArg Quiver.Hom.op ?_)
    refine Canon.RelativeJoin.hom_ext fun i ↦ ?_
    show (if (1 : Fin 2) = 0 then left i
      else right ((stdSimplex.objEquiv q.2).toOrderHom i)) =
        right ((stdSimplex.objEquiv q.2).toOrderHom i)
    exact if_neg (by decide)

/-- Restricting a simplex of the slim slice restricts its cylinder. -/
theorem cylinderMap_map (x : (slimSlice p) _⦋n⦌) (θ : (⦋m⦌ : SimplexCategory) ⟶ ⦋n⦌) :
    cylinderMap ((slimSlice p).map θ.op x) =
      ((K ◁ stdSimplex.map θ) ▷ Δ[1]) ≫ cylinderMap x :=
  SSet.hom_ext fun a ↦ ConcreteCategory.hom_ext _ _ fun q ↦ by
    show Y.map (collapse _ _).op (Y.map (joinMapRight a.unop θ).op ((family x).app a q.1.1)) = _
    refine (Y.map_comp_apply _ _ _).symm.trans ?_
    exact congrArg (fun f ↦ Y.map f ((family x).app a q.1.1))
      (congrArg Quiver.Hom.op (collapse_joinMapRight θ _ _))

/-- The map of the slim slice to the alternative slice. -/
noncomputable def collapseMap (p : K ⟶ Y) : slimSlice p ⟶ altSlice p where
  app n := ↾fun x ↦ ⟨(cylinderMap (n := n.unop.len) x,
      SSet.yonedaEquiv.symm (apex (n := n.unop.len) x)),
    ι₀_cylinderMap (n := n.unop.len) x, ι₁_cylinderMap (n := n.unop.len) x⟩
  naturality n _ φ := ConcreteCategory.hom_ext _ _ fun x ↦ altSlice.obj_ext
    (cylinderMap_map (n := n.unop.len) x φ.unop)
    (SSet.yonedaEquiv_symm_naturality_left φ.unop _).symm

/-- The cylinder of the image in the alternative slice. -/
theorem collapseMap_app_fst (x : (slimSlice p) _⦋n⦌) :
    ((collapseMap p).app (op ⦋n⦌) x).1.1 = cylinderMap x :=
  rfl

/-- The apex map of the image in the alternative slice. -/
theorem collapseMap_app_snd (x : (slimSlice p) _⦋n⦌) :
    ((collapseMap p).app (op ⦋n⦌) x).1.2 = SSet.yonedaEquiv.symm (apex x) :=
  rfl

end slimSlice

end InfinityCat
