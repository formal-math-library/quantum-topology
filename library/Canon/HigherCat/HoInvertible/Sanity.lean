import Canon.HigherCat.HoInvertible
import Canon.HigherCat.HoInvertible.Witnesses.EdgeClass

/-!
# Tests of the invertible arrows of a simplicial space

* The class of an arrow. Degenerate arrows have identities as classes, and a triangle composes
  the classes of its two short edges to the class of its long edge.
* Invertible arrows. In a Segal space the arrows whose class is an isomorphism are the arrows
  with a left and a right inverse for the composition of path components of spaces of arrows,
  `HigherCat.IsInvertible`. Degenerate arrows are invertible, the long edge of a triangle with
  invertible short edges is invertible, and in a Segal space invertibility depends only on the
  path component of the arrow in the space `X_1`. In the nerve of a category the invertible
  arrows are the isomorphisms: the arrow from `0` to `1` of the ordered set `0 < 1` is not
  invertible, and an arrow with a right inverse only is not invertible.
* The subspace of invertible elements. Its points are the invertible arrows; for a Segal space
  it is the space `HigherCat.invSpace`, a union of path components of `X_1`, and completeness
  says that the degeneracy map from `X_0` to it is a weak homotopy equivalence. For the nerve
  of a groupoid it is everything, for the ordered set `0 < 1` it is not, and for the category
  with two isomorphic objects it is strictly larger than the image of the degeneracy map.
-/

namespace HigherCat

universe v u

open CategoryTheory Simplicial Opposite NUpleSimplicialSpace

variable (X : SimplicialObject SSet.{u})

/-! ### The class of an arrow -/

/-- The class of the degenerate arrow on a point `x` of `X_0` is the identity of `x`, up to the
identification of the source and of the target of the degenerate arrow with `x`. -/
theorem hoClass_σ_zero (x : (X _⦋0⦌) _⦋0⦌) :
    hoClass X ((X.σ 0).app (op ⦋0⦌) x) =
      eqToHom (congrArg hoCat.mk
        ((mapSpace.edgeSource_σ X x).trans (mapSpace.edgeTarget_σ X x).symm)) := by
  have hs : edgeSource (ofSimplicial.obj X).zeroSlice ((X.σ 0).app (op ⦋0⦌) x) =
      (ofSimplicial.obj X).objZero x :=
    (mapSpace.edgeSource_σ X x).trans (ofSimplicial_objZero X x).symm
  have ht : edgeTarget (ofSimplicial.obj X).zeroSlice ((X.σ 0).app (op ⦋0⦌) x) =
      (ofSimplicial.obj X).objZero x :=
    (mapSpace.edgeTarget_σ X x).trans (ofSimplicial_objZero X x).symm
  have h := hoCat.homOfEdge_eq_eqToHom_comp (ofSimplicial.obj X) (mapSpace.edgeSource_σ X x)
    (mapSpace.edgeTarget_σ X x) ((X.σ 0).app (op ⦋0⦌) x) (ofSimplicial_objZero X _).symm
    (ofSimplicial_objZero X _).symm hs ht
  have e : hoCat.homOfEdge (X := ofSimplicial.obj X) (x := x) (y := x)
      ((X.σ 0).app (op ⦋0⦌) x) hs ht = 𝟙 _ := hoCat.homOfEdge_σ (ofSimplicial.obj X) x x hs ht
  rw [e, Category.id_comp, eqToHom_trans] at h
  exact h

/-- The classes of the two short edges of a triangle compose to the class of its long edge, up
to the identifications of the end points of the edges with the vertices of the triangle. -/
theorem hoClass_δ_two_comp_hoClass_δ_zero (t : (X _⦋2⦌) _⦋0⦌) :
    hoClass X ((X.δ 2).app (op ⦋0⦌) t) ≫
        eqToHom (congrArg hoCat.mk ((edgeTarget_δ X t 2).trans (edgeSource_δ X t 0).symm)) ≫
          hoClass X ((X.δ 0).app (op ⦋0⦌) t) =
      eqToHom (congrArg hoCat.mk ((edgeSource_δ X t 2).trans (edgeSource_δ X t 1).symm)) ≫
        hoClass X ((X.δ 1).app (op ⦋0⦌) t) ≫
          eqToHom (congrArg hoCat.mk ((edgeTarget_δ X t 1).trans (edgeTarget_δ X t 0).symm)) := by
  have hv : ∀ i : Fin 3, triangleVertex X t i =
      (ofSimplicial.obj X).objZero (triangleVertex X t i) :=
    fun i => (ofSimplicial_objZero X _).symm
  have s₂ : edgeSource X ((X.δ 2).app (op ⦋0⦌) t) = triangleVertex X t 0 := edgeSource_δ X t 2
  have t₂ : edgeTarget X ((X.δ 2).app (op ⦋0⦌) t) = triangleVertex X t 1 := edgeTarget_δ X t 2
  have s₀ : edgeSource X ((X.δ 0).app (op ⦋0⦌) t) = triangleVertex X t 1 := edgeSource_δ X t 0
  have t₀ : edgeTarget X ((X.δ 0).app (op ⦋0⦌) t) = triangleVertex X t 2 := edgeTarget_δ X t 0
  have s₁ : edgeSource X ((X.δ 1).app (op ⦋0⦌) t) = triangleVertex X t 0 := edgeSource_δ X t 1
  have t₁ : edgeTarget X ((X.δ 1).app (op ⦋0⦌) t) = triangleVertex X t 2 := edgeTarget_δ X t 1
  have hc : hoCat.homOfEdge (X := ofSimplicial.obj X) (x := triangleVertex X t 0)
        (y := triangleVertex X t 1) ((X.δ 2).app (op ⦋0⦌) t) (s₂.trans (hv 0))
        (t₂.trans (hv 1)) ≫
      hoCat.homOfEdge (X := ofSimplicial.obj X) (x := triangleVertex X t 1)
        (y := triangleVertex X t 2) ((X.δ 0).app (op ⦋0⦌) t) (s₀.trans (hv 1))
        (t₀.trans (hv 2)) =
      hoCat.homOfEdge (X := ofSimplicial.obj X) (x := triangleVertex X t 0)
        (y := triangleVertex X t 2) ((X.δ 1).app (op ⦋0⦌) t) (s₁.trans (hv 0))
        (t₁.trans (hv 2)) :=
    hoCat.homOfEdge_comp_of_triangle (ofSimplicial.obj X) t (hv 0) (hv 1) (hv 2)
  have e₂ : hoClass X ((X.δ 2).app (op ⦋0⦌) t) = _ :=
    hoCat.homOfEdge_eq_eqToHom_comp (ofSimplicial.obj X) s₂ t₂ ((X.δ 2).app (op ⦋0⦌) t)
      (ofSimplicial_objZero X _).symm (ofSimplicial_objZero X _).symm (s₂.trans (hv 0))
      (t₂.trans (hv 1))
  have e₀ : hoClass X ((X.δ 0).app (op ⦋0⦌) t) = _ :=
    hoCat.homOfEdge_eq_eqToHom_comp (ofSimplicial.obj X) s₀ t₀ ((X.δ 0).app (op ⦋0⦌) t)
      (ofSimplicial_objZero X _).symm (ofSimplicial_objZero X _).symm (s₀.trans (hv 1))
      (t₀.trans (hv 2))
  have e₁ : hoClass X ((X.δ 1).app (op ⦋0⦌) t) = _ :=
    hoCat.homOfEdge_eq_eqToHom_comp (ofSimplicial.obj X) s₁ t₁ ((X.δ 1).app (op ⦋0⦌) t)
      (ofSimplicial_objZero X _).symm (ofSimplicial_objZero X _).symm (s₁.trans (hv 0))
      (t₁.trans (hv 2))
  rw [e₂, e₀, e₁, ← hc]
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl, Category.id_comp]

/-! ### Invertible arrows -/

/-- An arrow with a left and a right inverse for the composition relation between path
components of spaces of arrows has an isomorphism as its class, in every simplicial space. -/
theorem isHoInvertible_of_isInvertible (f : (X _⦋1⦌) _⦋0⦌) (h : IsInvertible X f) :
    IsHoInvertible X f :=
  hoCat.isIso_homOfEdge_of_isInvertible (ofSimplicial.obj X) f _ _ h

/-- Degenerate arrows are invertible, in every simplicial space: the class of the degenerate
arrow on a point of `X_0` is an isomorphism. -/
theorem isHoInvertible_σ_zero (x : (X _⦋0⦌) _⦋0⦌) :
    IsHoInvertible X ((X.σ 0).app (op ⦋0⦌) x) := by
  rw [IsHoInvertible, hoClass_σ_zero]
  infer_instance

/-- In a Segal space, an arrow is invertible exactly when its path component in the space of
arrows from its source to its target has a left inverse and a right inverse for the composition
of path components: the two descriptions of the invertible arrows of a Segal space agree. -/
theorem isHoInvertible_iff_isInvertible (hX : IsSegalSpace X) (f : (X _⦋1⦌) _⦋0⦌) :
    IsHoInvertible X f ↔ IsInvertible X f :=
  hoCat.isIso_homOfEdge_iff_isInvertible (ofSimplicial.obj X) hX f _ _

/-- In a Segal space, invertibility of an arrow depends only on its path component in the space
`X_1`. -/
theorem isHoInvertible_iff_of_π₀_mk_eq (hX : IsSegalSpace X) {a b : (X _⦋1⦌) _⦋0⦌}
    (h : SSet.π₀.mk a = SSet.π₀.mk b) : IsHoInvertible X a ↔ IsHoInvertible X b :=
  ((isHoInvertible_iff_isInvertible X hX a).trans (isInvertible_iff_of_π₀_mk_eq X hX.1 h)).trans
    (isHoInvertible_iff_isInvertible X hX b).symm

/-- The long edge of a triangle with invertible short edges is invertible, in every simplicial
space: its class is, up to identifications of objects, the composite of the classes of the two
short edges. -/
theorem isHoInvertible_δ_one (t : (X _⦋2⦌) _⦋0⦌)
    (h₂ : IsHoInvertible X ((X.δ 2).app (op ⦋0⦌) t))
    (h₀ : IsHoInvertible X ((X.δ 0).app (op ⦋0⦌) t)) :
    IsHoInvertible X ((X.δ 1).app (op ⦋0⦌) t) := by
  have i₂ : IsIso (hoClass X ((X.δ 2).app (op ⦋0⦌) t)) := h₂
  have i₀ : IsIso (hoClass X ((X.δ 0).app (op ⦋0⦌) t)) := h₀
  have i : IsIso (eqToHom (congrArg hoCat.mk ((edgeSource_δ X t 2).trans
      (edgeSource_δ X t 1).symm)) ≫ hoClass X ((X.δ 1).app (op ⦋0⦌) t) ≫
        eqToHom (congrArg hoCat.mk ((edgeTarget_δ X t 1).trans (edgeTarget_δ X t 0).symm))) := by
    rw [← hoClass_δ_two_comp_hoClass_δ_zero]
    infer_instance
  have i' : IsIso (hoClass X ((X.δ 1).app (op ⦋0⦌) t) ≫
      eqToHom (congrArg hoCat.mk ((edgeTarget_δ X t 1).trans (edgeTarget_δ X t 0).symm))) :=
    IsIso.of_isIso_comp_left (eqToHom (congrArg hoCat.mk ((edgeSource_δ X t 2).trans
      (edgeSource_δ X t 1).symm))) _
  exact IsIso.of_isIso_comp_right (hoClass X ((X.δ 1).app (op ⦋0⦌) t))
    (eqToHom (congrArg hoCat.mk ((edgeTarget_δ X t 1).trans (edgeTarget_δ X t 0).symm)))

/-- In a constant simplicial space every arrow is an identity arrow, hence invertible. -/
theorem isHoInvertible_const_obj (K : SSet.{u}) (e : K _⦋0⦌) :
    IsHoInvertible ((Functor.const SimplexCategoryᵒᵖ).obj K) e :=
  isHoInvertible_of_isInvertible ((Functor.const SimplexCategoryᵒᵖ).obj K) e
    (isInvertible_const_obj K e)

/-- A map from a Segal space to a simplicial space sends invertible arrows to invertible
arrows. -/
theorem IsHoInvertible.map {X Y : SimplicialObject SSet.{u}} (hX : IsSegalSpace X) (φ : X ⟶ Y)
    {f : (X _⦋1⦌) _⦋0⦌} (h : IsHoInvertible X f) :
    IsHoInvertible Y ((φ.app (op ⦋1⦌)).app (op ⦋0⦌) f) :=
  isHoInvertible_of_isInvertible Y _ (((isHoInvertible_iff_isInvertible X hX f).1 h).map φ)

/-- In the nerve of a category, viewed as a simplicial space with discrete levels, an arrow is
invertible exactly when it is an isomorphism of the category. -/
theorem isHoInvertible_nerve_iff (C : Type u) [Category.{v} C] {a b : C} (f : a ⟶ b) :
    IsHoInvertible (nerve C ⋙ SimplicialObject.const (Type (max u v)))
      (ComposableArrows.mk₁ f) ↔ IsIso f :=
  (isHoInvertible_iff_isInvertible _ (isSegalSpace_nerve_comp_discrete C) _).trans
    (isInvertible_nerve_iff C f)

/-- In the nerve of the ordered set `0 < 1`, the arrow from `0` to `1` is not invertible, while
the identity arrow of `0` is. -/
theorem not_isHoInvertible_nerve_fin_two :
    ¬ IsHoInvertible (nerve (Fin 2) ⋙ SimplicialObject.const Type)
        (ComposableArrows.mk₁ (homOfLE (Fin.zero_le (1 : Fin 2)))) ∧
      IsHoInvertible (nerve (Fin 2) ⋙ SimplicialObject.const Type)
        (ComposableArrows.mk₁ (𝟙 (0 : Fin 2))) :=
  ⟨fun h => not_isInvertible_nerve_fin_two
      ((isHoInvertible_iff_isInvertible _ (isSegalSpace_nerve_comp_discrete (Fin 2)) _).1 h),
    (isHoInvertible_nerve_iff (Fin 2) (𝟙 0)).2 inferInstance⟩

/-- The successor map of `ℕ`, as an arrow of the monoid of the maps from `ℕ` to itself regarded
as a category with one object. -/
abbrev succArrow : SingleObj.star (Function.End ℕ) ⟶ SingleObj.star (Function.End ℕ) :=
  (Nat.succ : Function.End ℕ)

/-- The predecessor map of `ℕ`, as an arrow of the same category. -/
abbrev predArrow : SingleObj.star (Function.End ℕ) ⟶ SingleObj.star (Function.End ℕ) :=
  (Nat.pred : Function.End ℕ)

/-- An arrow with a right inverse only is not invertible: in the monoid of the maps from `ℕ` to
itself, regarded as a category with one object, the successor map followed by the predecessor
map is the identity, but the arrow of the successor map is not invertible. -/
theorem not_isHoInvertible_nerve_succArrow :
    succArrow ≫ predArrow = 𝟙 _ ∧
      ¬ IsHoInvertible (nerve (SingleObj (Function.End ℕ)) ⋙ SimplicialObject.const Type)
        (ComposableArrows.mk₁ succArrow) := by
  refine ⟨rfl, fun h => ?_⟩
  have h' := (isHoInvertible_nerve_iff (SingleObj (Function.End ℕ)) succArrow).1 h
  have e : inv succArrow ≫ succArrow = 𝟙 _ := IsIso.inv_hom_id succArrow
  have e0 := congrFun (show (Nat.succ ∘ (inv succArrow : Function.End ℕ) : ℕ → ℕ) = id from e) 0
  exact Nat.succ_ne_zero _ e0

/-! ### The subspace of invertible elements -/

/-- The points of the subspace of invertible elements are the invertible arrows. -/
theorem mem_hoInvertibles_obj_zero_iff (e : (X _⦋1⦌) _⦋0⦌) :
    e ∈ (hoInvertibles X).obj (op ⦋0⦌) ↔ IsHoInvertible X e := by
  have h : ∀ i : Fin 1, (X _⦋1⦌).map (SimplexCategory.const ⦋0⦌ ⦋0⦌ i).op e = e := fun i => by
    rw [Subsingleton.elim i 0, SimplexCategory.const_eq_id]
    simp
  constructor
  · intro he
    have h₀ := he 0
    rwa [h] at h₀
  · intro he i
    rw [h]
    exact he

/-- In every simplicial space the space of the arrows with a left and a right inverse for the
composition relation lies in the subspace of invertible elements. -/
theorem invSpace_le_hoInvertibles : invSpace X ≤ hoInvertibles X :=
  fun _ _ hs i => isHoInvertible_of_isInvertible X _ (hs i)

/-- For a Segal space the subspace of invertible elements is the space of invertible arrows
`invSpace`. -/
theorem hoInvertibles_eq_invSpace (hX : IsSegalSpace X) : hoInvertibles X = invSpace X :=
  le_antisymm (fun _ _ hs i => (isHoInvertible_iff_isInvertible X hX _).1 (hs i))
    (invSpace_le_hoInvertibles X)

/-- For a Segal space the subspace of invertible elements is a union of path components of the
space `X_1`: a simplex of `X_1` lies in it as soon as one of its vertices is an invertible
arrow. -/
theorem mem_hoInvertibles_obj_iff_of_isSegalSpace (hX : IsSegalSpace X)
    (n : SimplexCategoryᵒᵖ) (s : (X _⦋1⦌).obj n) (i : Fin (n.unop.len + 1)) :
    s ∈ (hoInvertibles X).obj n ↔
      IsHoInvertible X ((X _⦋1⦌).map (SimplexCategory.const ⦋0⦌ n.unop i).op s) := by
  rw [hoInvertibles_eq_invSpace X hX, isHoInvertible_iff_isInvertible X hX]
  exact mem_invSpace_obj_iff_of_kanComplex X hX.1 n s i

/-- In every simplicial space the degeneracy map from `X_0` to `X_1` takes its values in the
subspace of invertible elements. -/
theorem range_σ_zero_le_hoInvertibles : SSet.Subcomplex.range (X.σ 0) ≤ hoInvertibles X :=
  (range_σ_zero_le_invSpace X).trans (invSpace_le_hoInvertibles X)

/-- A Segal space is complete exactly when the degeneracy map from `X_0` to the subspace of
invertible elements is a weak homotopy equivalence. -/
theorem isCompleteSegalSpace_iff_isWeakEquivalence_hoInvertibles (hX : IsSegalSpace X) :
    IsCompleteSegalSpace X ↔
      ∃ φ : X _⦋0⦌ ⟶ (hoInvertibles X : SSet.{u}),
        φ ≫ (hoInvertibles X).ι = X.σ 0 ∧ IsWeakEquivalence φ := by
  rw [hoInvertibles_eq_invSpace X hX, isCompleteSegalSpace_iff_exists]
  exact ⟨fun h => h.2, fun h => ⟨hX, h⟩⟩

/-- In the nerve of a category, the `1`-simplex of an arrow lies in the subspace of invertible
elements exactly when the arrow is an isomorphism. -/
theorem mk₁_mem_hoInvertibles_nerve_iff (C : Type u) [Category.{v} C] {a b : C} (f : a ⟶ b) :
    ComposableArrows.mk₁ f ∈
        (hoInvertibles (nerve C ⋙ SimplicialObject.const (Type (max u v)))).obj (op ⦋0⦌) ↔
      IsIso f :=
  (mem_hoInvertibles_obj_zero_iff _ _).trans (isHoInvertible_nerve_iff C f)

/-- In the nerve of the ordered set `0 < 1`, the arrow from `0` to `1` does not lie in the
subspace of invertible elements, while the identity arrow of `0` does. -/
theorem mk₁_mem_hoInvertibles_nerve_fin_two :
    ComposableArrows.mk₁ (homOfLE (Fin.zero_le (1 : Fin 2))) ∉
        (hoInvertibles (nerve (Fin 2) ⋙ SimplicialObject.const Type)).obj (op ⦋0⦌) ∧
      ComposableArrows.mk₁ (𝟙 (0 : Fin 2)) ∈
        (hoInvertibles (nerve (Fin 2) ⋙ SimplicialObject.const Type)).obj (op ⦋0⦌) :=
  ⟨fun h => not_isHoInvertible_nerve_fin_two.1 ((mem_hoInvertibles_obj_zero_iff _ _).1 h),
    (mk₁_mem_hoInvertibles_nerve_iff (Fin 2) (𝟙 0)).2 inferInstance⟩

/-- For the nerve of a category the subspace of invertible elements is all of level `1` exactly
when every arrow of the category is an isomorphism. -/
theorem hoInvertibles_nerve_eq_top_iff (C : Type u) [Category.{v} C] :
    hoInvertibles (nerve C ⋙ SimplicialObject.const (Type (max u v))) = ⊤ ↔
      ∀ (a b : C) (f : a ⟶ b), IsIso f := by
  rw [hoInvertibles_eq_invSpace _ (isSegalSpace_nerve_comp_discrete C)]
  constructor
  · intro h a b f
    refine (mk₁_mem_invSpace_nerve_iff C f).1 ?_
    rw [h]
    trivial
  · intro h
    refine top_unique fun n e _ => ?_
    exact (mem_invSpace_comp_discrete_iff (nerve C) n e).2
      ((isInvertible_nerve_iff_isIso_hom C e).2 (h _ _ _))

/-- In the nerve of the category with two objects and exactly one arrow between any two of
them, the arrow from one object to the other lies in the subspace of invertible elements but
not in the image of the degeneracy map: the subspace holds more than the identity arrows. -/
theorem mk₁_mem_hoInvertibles_nerve_codiscrete_bool :
    ComposableArrows.mk₁ (Codiscrete.iso (Codiscrete.mk false) (Codiscrete.mk true)).hom ∈
        (hoInvertibles (nerve (Codiscrete Bool) ⋙ SimplicialObject.const Type)).obj (op ⦋0⦌) ∧
      ComposableArrows.mk₁ (Codiscrete.iso (Codiscrete.mk false) (Codiscrete.mk true)).hom ∉
        (SSet.Subcomplex.range (SimplicialObject.σ (C := SSet.{0})
          (nerve (Codiscrete Bool) ⋙ SimplicialObject.const Type) (n := 0) 0)).obj
            (op ⦋0⦌) := by
  refine ⟨(mk₁_mem_hoInvertibles_nerve_iff (Codiscrete Bool) _).2 inferInstance, ?_⟩
  rintro ⟨v, hv⟩
  have h0 := congrArg (fun F : ComposableArrows (Codiscrete Bool) 1 => (F.obj 0).as) hv
  have h1 := congrArg (fun F : ComposableArrows (Codiscrete Bool) 1 => (F.obj 1).as) hv
  exact absurd (h0.symm.trans h1) (by decide)

/-- In a constant simplicial space the subspace of invertible elements is all of level `1`. -/
theorem hoInvertibles_const_obj (K : SSet.{u}) :
    hoInvertibles ((Functor.const SimplexCategoryᵒᵖ).obj K) = ⊤ :=
  top_unique ((invSpace_const_obj K).symm.le.trans (invSpace_le_hoInvertibles _))

end HigherCat
