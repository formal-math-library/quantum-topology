import Canon.InfinityCat.OverSlice
import Canon.Lemmas.InfinityCat.Boundary
import Canon.Lemmas.InfinityCat.MappingSpaces.FatSliceFibre
import Canon.Lemmas.InfinityCat.OverSliceLifting
import Canon.Lemmas.InfinityCat.OverSliceRightFibration

/-!
# Tests for the fat slice over a diagram

* The vertices of the slice over `t : Y ⟶ W` that project to a vertex `y` are the cones over
  `t` with vertex `y`: the maps `Y ⊗ Δ[1] ⟶ W` from the constant map at `y` to `t`.
* Over a vertex `x`, the slice has a vertex projecting to `y` exactly when there is an edge
  from `y` to `x`: every edge gives a vertex of the slice over its target, and every vertex of
  the slice over `x` gives an edge to `x`.
* Over an object of an infinity-category the projection of the slice is a right fibration, and its
  fibre over `y` is the space of maps from `y`.
* Over a diagram without vertices the slice is the ambient simplicial set: the projection is
  bijective on simplices.
* In the nerve of a preorder, the slice over `t` is the part of the preorder below `t`: a map
  `Δ[n] ⟶ nerve P` is the projection of a simplex of the slice exactly when each of its
  vertices is a lower bound of the vertices of `t`, and then of exactly one simplex.
* In the nerve of the natural numbers, the slice over `b` has a vertex projecting to `a`
  exactly when `a ≤ b`.
* For every `X`, the maps `X ⟶ W // t` are, naturally in `X`, the maps `X ⋄ Y ⟶ W` which are
  `t` on `Y`: the slice is right adjoint to `X ↦ (Y ⟶ X ⋄ Y)`.
* The fat slice is not the slice defined by joins: in the simplicial set of labellings of
  edges by booleans, over the constant edge `t` at a vertex `y`, the fat slice has more vertices
  over `y` than there are triangles with first vertex `y` and opposite edge `t`.
-/

namespace InfinityCat.OverSliceSanity

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

universe u

variable {Y W : SSet.{u}} {P : Type u} [Preorder P]

/-- The slice over `t` has a vertex projecting to `y` exactly when there is a cone over `t`
with vertex `y`: a map `Y ⊗ Δ[1] ⟶ W` which is constant at `y` over the start vertex of the
interval and `t` over its end vertex. -/
theorem altSliceOver_vertex_iff_cone (t : Y ⟶ W) (y : W _⦋0⦌) :
    (∃ s : (altSliceOver t) _⦋0⦌, (altSliceOver.forget t).app _ s = y) ↔
      ∃ h : Y ⊗ Δ[1] ⟶ W, ι₀ ≫ h = const y ∧ ι₁ ≫ h = t := by
  constructor
  · rintro ⟨⟨⟨G, v⟩, h₀, h₁⟩, hs⟩
    dsimp only at h₀ h₁
    have hy : SSet.yonedaEquiv v = y := hs
    refine ⟨(lift (const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 Y) ▷ Δ[1]) ≫ G, ?_, ?_⟩
    · rw [ι₀_comp_assoc, h₀, lift_fst_assoc, const_comp, ← hy]
      exact congrArg const (yonedaEquiv_zero v).symm
    · rw [ι₁_comp_assoc, h₁, lift_snd_assoc, Category.id_comp]
  · rintro ⟨h, h₀, rfl⟩
    refine ⟨⟨⟨(snd Δ[0] Y ▷ Δ[1]) ≫ h, const y⟩, ?_, ?_⟩, yonedaEquiv_const y⟩
    · rw [ι₀_comp_assoc, h₀, comp_const, comp_const]
    · rw [ι₁_comp_assoc]

/-- The slice over a vertex `x` has a vertex projecting to `y` exactly when there is an edge
from `y` to `x`. -/
theorem altSliceOver_vertex_iff_edge (x y : W _⦋0⦌) :
    (∃ s : (altSliceOver (SSet.yonedaEquiv.symm x)) _⦋0⦌,
      (altSliceOver.forget (SSet.yonedaEquiv.symm x)).app _ s = y) ↔ Nonempty (Edge y x) := by
  rw [altSliceOver_vertex_iff_cone]
  constructor
  · rintro ⟨h, h₀, h₁⟩
    have e := homotopyEdge h (stdSimplex.obj₀Equiv.symm 0)
    rw [h₀, h₁, const_app_zero, ← yonedaEquiv_zero, Equiv.apply_symm_apply] at e
    exact ⟨e⟩
  · rintro ⟨e⟩
    have h₁ : (SSet.yonedaEquiv.symm e.edge).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) = x := by
      rw [← δ_zero_yonedaEquiv, Equiv.apply_symm_apply, e.tgt_eq]
    have h₀ : (SSet.yonedaEquiv.symm e.edge).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) = y := by
      rw [← δ_one_yonedaEquiv, Equiv.apply_symm_apply, e.src_eq]
    refine ⟨snd Δ[0] Δ[1] ≫ SSet.yonedaEquiv.symm e.edge, ?_, ?_⟩
    · rw [← Category.assoc, ι₀_snd, const_comp, h₀]
    · rw [← Category.assoc, ι₁_snd, const_comp, h₁]
      exact (Equiv.eq_symm_apply _).2 (yonedaEquiv_const x)

/-- Every edge `e` of `W` gives a vertex of the slice over the target of `e` that projects to
the source of `e`. -/
theorem altSliceOver_exists_vertex_of_edge (e : W _⦋1⦌) :
    ∃ s : (altSliceOver (SSet.yonedaEquiv.symm (W.δ 0 e))) _⦋0⦌,
      (altSliceOver.forget (SSet.yonedaEquiv.symm (W.δ 0 e))).app _ s = W.δ 1 e :=
  (altSliceOver_vertex_iff_edge _ _).2 ⟨Edge.mk e rfl rfl⟩

/-- Every vertex `s` of the slice over a vertex `x` gives an edge of `W` from the projection
of `s` to `x`. -/
theorem altSliceOver_exists_edge_of_vertex (x : W _⦋0⦌)
    (s : (altSliceOver (SSet.yonedaEquiv.symm x)) _⦋0⦌) :
    ∃ e : W _⦋1⦌, W.δ 1 e = (altSliceOver.forget (SSet.yonedaEquiv.symm x)).app _ s ∧
      W.δ 0 e = x := by
  obtain ⟨e⟩ := (altSliceOver_vertex_iff_edge x _).1 ⟨s, rfl⟩
  exact ⟨e.edge, e.src_eq, e.tgt_eq⟩

/-- The slice of an infinity-category over an object is a right fibration over it. -/
theorem altSliceOver_isRightFibration [Quasicategory W] (x : W _⦋0⦌) :
    IsRightFibration (altSliceOver.forget (SSet.yonedaEquiv.symm x : Δ[0] ⟶ W)) :=
  (LiftsHomotopiesFromOne.altSliceOver_forget x).isRightFibration

/-- The fibre over `y` of the slice over `x` is the space of maps from `y` to `x`. -/
theorem altSliceOver_exists_isPullback_homSpace (y x : W _⦋0⦌) :
    ∃ i : homSpace W y x ⟶ altSliceOver (SSet.yonedaEquiv.symm x),
      IsPullback i (stdSimplex.isTerminalObj₀.from _) (altSliceOver.forget _)
        (const y : Δ[0] ⟶ W) :=
  ⟨_, altSliceOver.isPullback_ofHomSpace⟩

/-- Over a diagram without vertices the slice is the ambient simplicial set: the projection
is bijective on simplices. -/
theorem altSliceOver_forget_bijective_of_isEmpty [IsEmpty (Y _⦋0⦌)] (t : Y ⟶ W)
    (n : SimplexCategoryᵒᵖ) : Function.Bijective ((altSliceOver.forget t).app n) := by
  have h₁ : IsEmpty ((stdSimplex.obj n.unop ⊗ Y) _⦋0⦌) :=
    inferInstanceAs (IsEmpty ((stdSimplex.obj n.unop) _⦋0⦌ × Y _⦋0⦌))
  have h₂ : IsEmpty (((stdSimplex.obj n.unop ⊗ Y) ⊗ Δ[1]) _⦋0⦌) :=
    inferInstanceAs (IsEmpty ((stdSimplex.obj n.unop ⊗ Y) _⦋0⦌ × (Δ[1] : SSet.{u}) _⦋0⦌))
  constructor
  · intro s s' h
    exact Subtype.ext (Prod.ext (hom_ext_of_isEmpty_vertex _ _) (SSet.yonedaEquiv.injective h))
  · intro w
    exact ⟨⟨⟨(fst _ _ ≫ snd _ _) ≫ t, SSet.yonedaEquiv.symm w⟩, hom_ext_of_isEmpty_vertex _ _,
      hom_ext_of_isEmpty_vertex _ _⟩, SSet.yonedaEquiv.apply_symm_apply w⟩

/-- In the nerve of a preorder, every vertex of the projection of a simplex of the slice over
`t` is a lower bound of the vertices of `t`. -/
theorem altSliceOver_nerve_le (t : Y ⟶ nerve P) {n : SimplexCategoryᵒᵖ}
    (s : (altSliceOver t).obj n) (a : (stdSimplex.obj n.unop) _⦋0⦌) (y : Y _⦋0⦌) :
    nerveEquiv ((SSet.yonedaEquiv.symm ((altSliceOver.forget t).app n s)).app _ a) ≤
      nerveEquiv (t.app _ y) := by
  obtain ⟨⟨G, v⟩, h₀, h₁⟩ := s
  dsimp only at h₀ h₁
  have h := nerve_homotopy_le G ((a, y) : (stdSimplex.obj n.unop ⊗ Y) _⦋0⦌)
  rw [h₀, h₁] at h
  exact (le_of_eq (congrArg (fun f : stdSimplex.obj n.unop ⟶ nerve P ↦
    nerveEquiv (f.app _ a)) (SSet.yonedaEquiv.symm_apply_apply v))).trans h

/-- In the nerve of a preorder, every map `Δ[n] ⟶ nerve P` whose vertices are all lower
bounds of the vertices of `t` is the projection of exactly one simplex of the slice over
`t`. -/
theorem altSliceOver_nerve_existsUnique (t : Y ⟶ nerve P) {n : SimplexCategoryᵒᵖ}
    (v : stdSimplex.obj n.unop ⟶ nerve P)
    (hv : ∀ (a : (stdSimplex.obj n.unop) _⦋0⦌) (y : Y _⦋0⦌),
      nerveEquiv (v.app _ a) ≤ nerveEquiv (t.app _ y)) :
    ∃! s : (altSliceOver t).obj n, (altSliceOver.forget t).app n s = SSet.yonedaEquiv v := by
  obtain ⟨G, h₀, h₁⟩ := exists_nerve_homotopy (fst _ Y ≫ v) (snd _ Y ≫ t) (fun w ↦ hv w.1 w.2)
  refine ⟨⟨⟨G, v⟩, h₀, h₁⟩, rfl, ?_⟩
  rintro ⟨⟨G', v'⟩, h₀', h₁'⟩ hs
  dsimp only at h₀' h₁'
  obtain rfl : v' = v := SSet.yonedaEquiv.injective hs
  exact Subtype.ext (Prod.ext (nerve_homotopy_ext (h₀'.trans h₀.symm) (h₁'.trans h₁.symm)) rfl)

/-- In the nerve of the natural numbers, the slice over `b` has a vertex projecting to `a`
exactly when `a ≤ b`. -/
theorem altSliceOver_nerve_nat_vertex_iff (a b : ℕ) :
    (∃ s : (altSliceOver
        (SSet.yonedaEquiv.symm (nerveEquiv.symm b) : (Δ[0] : SSet.{0}) ⟶ nerve ℕ)) _⦋0⦌,
      (altSliceOver.forget
        (SSet.yonedaEquiv.symm (nerveEquiv.symm b) : (Δ[0] : SSet.{0}) ⟶ nerve ℕ)).app
          (op ⦋0⦌) s = nerveEquiv.symm a) ↔ a ≤ b :=
  (altSliceOver_vertex_iff_edge (W := nerve ℕ) _ _).trans (nerve_nonempty_edge_iff_le a b)

/-! ### The adjunction with the fat join -/

open Limits in
/-- The fat join `X ⋄ Y`: the cylinder on `X ⊗ Y` with its start collapsed to `X` by the first
projection and its end collapsed to `Y` by the second. -/
noncomputable def fatJoin (X Y : SSet.{u}) : SSet.{u} :=
  pushout (coprod.desc (ι₀ : X ⊗ Y ⟶ (X ⊗ Y) ⊗ Δ[1]) ι₁) (coprod.map (fst X Y) (snd X Y))

open Limits in
/-- The inclusion of the second end into the fat join. -/
noncomputable def fatJoinInr (X Y : SSet.{u}) : Y ⟶ fatJoin X Y :=
  coprod.inr ≫ pushout.inr _ _

open Limits in
/-- The start of the cylinder is collapsed onto the first factor. -/
theorem fatJoin_start (X Y : SSet.{u}) :
    ι₀ ≫ pushout.inl (coprod.desc (ι₀ : X ⊗ Y ⟶ (X ⊗ Y) ⊗ Δ[1]) ι₁)
        (coprod.map (fst X Y) (snd X Y)) =
      fst X Y ≫ coprod.inl ≫ pushout.inr _ _ := by
  have h := congrArg (coprod.inl ≫ ·) (pushout.condition
    (f := coprod.desc (ι₀ : X ⊗ Y ⟶ (X ⊗ Y) ⊗ Δ[1]) ι₁) (g := coprod.map (fst X Y) (snd X Y)))
  simpa only [coprod.inl_desc_assoc, coprod.inl_map_assoc] using h

open Limits in
/-- The end of the cylinder is collapsed onto the second factor. -/
theorem fatJoin_end (X Y : SSet.{u}) :
    ι₁ ≫ pushout.inl (coprod.desc (ι₀ : X ⊗ Y ⟶ (X ⊗ Y) ⊗ Δ[1]) ι₁)
        (coprod.map (fst X Y) (snd X Y)) =
      snd X Y ≫ coprod.inr ≫ pushout.inr _ _ := by
  have h := congrArg (coprod.inr ≫ ·) (pushout.condition
    (f := coprod.desc (ι₀ : X ⊗ Y ⟶ (X ⊗ Y) ⊗ Δ[1]) ι₁) (g := coprod.map (fst X Y) (snd X Y)))
  simpa only [coprod.inr_desc_assoc, coprod.inr_map_assoc] using h

open Limits in
/-- The map of fat joins induced by a map of the first factor. -/
noncomputable def fatJoinMap {X' X : SSet.{u}} (g : X' ⟶ X) (Y : SSet.{u}) :
    fatJoin X' Y ⟶ fatJoin X Y :=
  pushout.desc ((g ▷ Y ▷ Δ[1]) ≫ pushout.inl _ _) (coprod.map g (𝟙 Y) ≫ pushout.inr _ _) (by
    ext : 1
    · simp only [coprod.inl_desc_assoc, coprod.inl_map_assoc]
      exact (ι₀_comp_assoc _ _).trans ((congrArg ((g ▷ Y) ≫ ·) (fatJoin_start X Y)).trans
        ((whiskerRight_fst_assoc g Y _).trans
          (congrArg (fst X' Y ≫ ·) (coprod.inl_map_assoc g (𝟙 Y) _).symm)))
    · simp only [coprod.inr_desc_assoc, coprod.inr_map_assoc]
      exact (ι₁_comp_assoc _ _).trans ((congrArg ((g ▷ Y) ≫ ·) (fatJoin_end X Y)).trans
        ((whiskerRight_snd_assoc g Y _).trans (congrArg (snd X' Y ≫ ·)
          ((coprod.inr_map_assoc g (𝟙 Y) _).trans (Category.id_comp _)).symm))))

open Limits in
/-- Maps to the fat slice over `t` are the maps out of the fat join which are `t` on `Y`. -/
noncomputable def fatJoinHomEquiv (t : Y ⟶ W) (X : SSet.{u}) :
    (X ⟶ altSliceOver t) ≃ { k : fatJoin X Y ⟶ W // fatJoinInr X Y ≫ k = t } where
  toFun s := ⟨pushout.desc ((s ▷ Y ▷ Δ[1]) ≫ altSliceOver.eval t)
      (coprod.desc (s ≫ altSliceOver.forget t) t) (by
        ext : 1
        · simp only [coprod.inl_desc_assoc, coprod.inl_map_assoc, coprod.inl_desc]
          exact (ι₀_comp_assoc _ _).trans ((congrArg ((s ▷ Y) ≫ ·) (altSliceOver.ι₀_eval t)).trans
            (whiskerRight_fst_assoc s Y _))
        · simp only [coprod.inr_desc_assoc, coprod.inr_map_assoc, coprod.inr_desc]
          exact (ι₁_comp_assoc _ _).trans ((congrArg ((s ▷ Y) ≫ ·) (altSliceOver.ι₁_eval t)).trans
            (whiskerRight_snd_assoc s Y _))),
    (Category.assoc _ _ _).trans
      ((congrArg (coprod.inr ≫ ·) (pushout.inr_desc _ _ _)).trans (coprod.inr_desc _ _))⟩
  invFun k := altSliceOver.lift (pushout.inl _ _ ≫ k.1) (coprod.inl ≫ pushout.inr _ _ ≫ k.1)
    ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ k.1) (fatJoin_start X Y)).trans
      (by simp only [fatJoin, Category.assoc])))
    ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ k.1) (fatJoin_end X Y)).trans
      ((Category.assoc _ _ _).trans (congrArg (snd X Y ≫ ·) k.2))))
  left_inv s := by
    apply altSliceOver.hom_ext
    · rw [altSliceOver.lift_eval]
      exact pushout.inl_desc _ _ _
    · rw [altSliceOver.lift_forget, pushout.inr_desc, coprod.inl_desc]
  right_inv k := by
    apply Subtype.ext
    apply pushout.hom_ext
    · rw [pushout.inl_desc, altSliceOver.lift_eval]
    · rw [pushout.inr_desc]
      ext : 1
      · rw [coprod.inl_desc, altSliceOver.lift_forget]
      · rw [coprod.inr_desc]
        exact k.2.symm.trans (Category.assoc _ _ _)

/-- The fat slice is right adjoint to the fat join with `Y`: for every `X` the maps to the
slice over `t` correspond bijectively to the maps out of `X ⋄ Y` which are `t` on `Y`, and
naturally in `X`. -/
theorem altSliceOver_adjunction (t : Y ⟶ W) :
    ∃ e : ∀ X : SSet.{u}, (X ⟶ altSliceOver t) ≃
        { k : fatJoin X Y ⟶ W // fatJoinInr X Y ≫ k = t },
      ∀ (X' X : SSet.{u}) (g : X' ⟶ X) (s : X ⟶ altSliceOver t),
        (e X' (g ≫ s)).1 = fatJoinMap g Y ≫ (e X s).1 := by
  refine ⟨fatJoinHomEquiv t, fun X' X g s ↦ ?_⟩
  apply Limits.pushout.hom_ext
  · refine (Limits.pushout.inl_desc _ _ _).trans ?_
    refine Eq.trans ?_ (((congrArg (· ≫ _) (Limits.pushout.inl_desc _ _ _)).trans
      ((Category.assoc _ _ _).trans
        (congrArg ((g ▷ Y ▷ Δ[1]) ≫ ·) (Limits.pushout.inl_desc _ _ _)))).symm.trans
      (Category.assoc _ _ _))
    simp only [MonoidalCategory.comp_whiskerRight, Category.assoc]
  · refine (Limits.pushout.inr_desc _ _ _).trans ?_
    refine Eq.trans ?_ (((congrArg (· ≫ _) (Limits.pushout.inr_desc _ _ _)).trans
      ((Category.assoc _ _ _).trans
        (congrArg (Limits.coprod.map g (𝟙 Y) ≫ ·) (Limits.pushout.inr_desc _ _ _)))).symm.trans
      (Category.assoc _ _ _))
    rw [Limits.coprod.map_desc, Category.id_comp, Category.assoc]

open Limits in
/-- Under the adjunction the projection of a map to the slice is its restriction to the first
end `X` of the fat join. -/
theorem altSliceOver_adjunction_forget (t : Y ⟶ W) {X : SSet.{u}} (s : X ⟶ altSliceOver t) :
    coprod.inl ≫ pushout.inr _ _ ≫ (fatJoinHomEquiv t X s).1 = s ≫ altSliceOver.forget t :=
  (congrArg (coprod.inl ≫ ·) (pushout.inr_desc _ _ _)).trans (coprod.inl_desc _ _)

/-! ### The fat slice is not the slice by joins -/

/-- The simplicial set of boolean labellings of edges: an `n`-simplex labels every pair
`i ≤ j` of vertices of the standard `n`-simplex. -/
def edgeLabellings : SSet.{0} where
  obj n := { p : Fin (n.unop.len + 1) × Fin (n.unop.len + 1) // p.1 ≤ p.2 } → Bool
  map φ := ↾fun f p ↦ f ⟨(φ.unop.toOrderHom p.1.1, φ.unop.toOrderHom p.1.2),
    φ.unop.toOrderHom.monotone p.2⟩

/-- The vertex of `edgeLabellings` with label false. -/
def falseVertex : edgeLabellings _⦋0⦌ := fun _ ↦ false

/-- The map from the square to `edgeLabellings` with the prescribed labels on the edges from
the start of the interval to its end and false on the others. -/
def squareLabels (g : { p : Fin 2 × Fin 2 // p.1 ≤ p.2 } → Bool) :
    (Δ[1] ⊗ Δ[1] : SSet.{0}) ⟶ edgeLabellings where
  app n := ↾fun x p ↦
    if (stdSimplex.objEquiv x.2).toOrderHom p.1.1 = 0 ∧
        (stdSimplex.objEquiv x.2).toOrderHom p.1.2 = 1 then
      g ⟨((stdSimplex.objEquiv x.1).toOrderHom p.1.1, (stdSimplex.objEquiv x.1).toOrderHom p.1.2),
        (stdSimplex.objEquiv x.1).toOrderHom.monotone p.2⟩
    else false

/-- The value of `squareLabels g` on a pair of vertices of a simplex of the square. -/
theorem squareLabels_apply (g : { p : Fin 2 × Fin 2 // p.1 ≤ p.2 } → Bool)
    {n : SimplexCategoryᵒᵖ} (x : (Δ[1] ⊗ Δ[1] : SSet.{0}).obj n)
    (p : { p : Fin (n.unop.len + 1) × Fin (n.unop.len + 1) // p.1 ≤ p.2 }) :
    (squareLabels g).app n x p =
      if (stdSimplex.objEquiv x.2).toOrderHom p.1.1 = 0 ∧
          (stdSimplex.objEquiv x.2).toOrderHom p.1.2 = 1 then
        g ⟨((stdSimplex.objEquiv x.1).toOrderHom p.1.1,
          (stdSimplex.objEquiv x.1).toOrderHom p.1.2),
          (stdSimplex.objEquiv x.1).toOrderHom.monotone p.2⟩
      else false :=
  rfl

/-- On the start of the interval all labels of `squareLabels g` are false. -/
theorem squareLabels_start (g : { p : Fin 2 × Fin 2 // p.1 ≤ p.2 } → Bool) :
    ι₀ ≫ squareLabels g = const falseVertex := by
  ext n x
  funext p
  refine (squareLabels_apply g (ι₀.app n x) p).trans ((if_neg ?_).trans rfl)
  exact fun h ↦ (by decide : (0 : Fin 2) ≠ 1) h.2

/-- On the end of the interval all labels of `squareLabels g` are false. -/
theorem squareLabels_end (g : { p : Fin 2 × Fin 2 // p.1 ≤ p.2 } → Bool) :
    ι₁ ≫ squareLabels g = const falseVertex := by
  ext n x
  funext p
  refine (squareLabels_apply g (ι₁.app n x) p).trans ((if_neg ?_).trans rfl)
  exact fun h ↦ (by decide : (1 : Fin 2) ≠ 0) h.1

/-- The fat slice is not the slice defined by joins, whose vertices over `y`, for a constant
edge `t` at `y`, are the triangles with first vertex `y` and opposite edge `t`: there is a
simplicial set where the fat slice has more vertices over `y`. -/
theorem altSliceOver_vertices_not_join :
    ∃ (W : SSet.{0}) (y : W _⦋0⦌), ¬ Nonempty
      ({ s : (altSliceOver (const y : Δ[1] ⟶ W)) _⦋0⦌ //
          (altSliceOver.forget (const y : Δ[1] ⟶ W)).app _ s = y } ↪
        { σ : W _⦋2⦌ // W.δ 0 σ = W.σ 0 y ∧ W.δ 1 (W.δ 2 σ) = y }) := by
  refine ⟨edgeLabellings, falseVertex, ?_⟩
  rintro ⟨F⟩
  let P := { p : Fin 2 × Fin 2 // p.1 ≤ p.2 }
  -- each labelling of the three edges from the start to the end gives a vertex
  let vert : (P → Bool) → { s : (altSliceOver (const falseVertex : Δ[1] ⟶ edgeLabellings)) _⦋0⦌ //
      (altSliceOver.forget (const falseVertex : Δ[1] ⟶ edgeLabellings)).app _ s = falseVertex } :=
    fun g ↦ ⟨⟨⟨(snd Δ[0] Δ[1] ▷ Δ[1]) ≫ squareLabels g, const falseVertex⟩,
      (ι₀_comp_assoc _ _).trans ((congrArg (snd Δ[0] Δ[1] ≫ ·) (squareLabels_start g)).trans
        ((comp_const _ _).trans (comp_const _ _).symm)),
      (ι₁_comp_assoc _ _).trans ((congrArg (snd Δ[0] Δ[1] ≫ ·) (squareLabels_end g)).trans
        ((comp_const _ _).trans (comp_const _ _).symm))⟩, yonedaEquiv_const _⟩
  have hvert : Function.Injective vert := by
    intro g g' h
    funext p
    have hp : ∀ k : P → Bool, (vert k).1.1.1.app (op ⦋1⦌)
        (((stdSimplex.objEquiv.symm (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0),
          stdSimplex.objEquiv.symm (SimplexCategory.mkOfLe p.1.1 p.1.2 p.2)),
          stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)) : ((Δ[0] ⊗ Δ[1]) ⊗ Δ[1] : SSet.{0}).obj (op ⦋1⦌))
        (⟨((0 : Fin 2), (1 : Fin 2)), Fin.zero_le _⟩ : P) = k p :=
      fun k ↦ by
        refine (squareLabels_apply k (n := op ⦋1⦌)
          ((stdSimplex.objEquiv.symm (SimplexCategory.mkOfLe p.1.1 p.1.2 p.2),
            stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))) ⟨((0 : Fin 2), (1 : Fin 2)), Fin.zero_le _⟩).trans ?_
        exact (if_pos ⟨rfl, rfl⟩).trans rfl
    rw [← hp g, h, hp g']
  -- a triangle with the prescribed vertex and opposite edge has two free labels
  let free : { σ : edgeLabellings _⦋2⦌ // edgeLabellings.δ 0 σ = edgeLabellings.σ 0 falseVertex ∧
      edgeLabellings.δ 1 (edgeLabellings.δ 2 σ) = falseVertex } → Bool × Bool :=
    fun σ ↦ (σ.1 (⟨((0 : Fin 3), (1 : Fin 3)), Fin.zero_le _⟩ : { p : Fin 3 × Fin 3 // p.1 ≤ p.2 }),
      σ.1 (⟨((0 : Fin 3), (2 : Fin 3)), Fin.zero_le _⟩ : { p : Fin 3 × Fin 3 // p.1 ≤ p.2 }))
  have hfree : Function.Injective free := by
    intro σ τ h
    apply Subtype.ext
    have h₀ := congrFun (σ.2.1.trans τ.2.1.symm)
    have h₂ := congrFun (σ.2.2.trans τ.2.2.symm)
    funext ⟨⟨i, j⟩, hij⟩
    change Fin 3 at i j
    fin_cases i <;> fin_cases j
    · exact h₂ ⟨((0 : Fin 1), (0 : Fin 1)), le_rfl⟩
    · exact congrArg Prod.fst h
    · exact congrArg Prod.snd h
    · exact absurd hij (by decide)
    · exact h₀ ⟨((0 : Fin 2), (0 : Fin 2)), le_rfl⟩
    · exact h₀ ⟨((0 : Fin 2), (1 : Fin 2)), Fin.zero_le _⟩
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)
    · exact h₀ ⟨((1 : Fin 2), (1 : Fin 2)), le_rfl⟩
  have hcard := Fintype.card_le_of_injective _ (hfree.comp (F.injective.comp hvert))
  revert hcard
  decide

end InfinityCat.OverSliceSanity
