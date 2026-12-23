import Canon.Export.Higher.LiftSpace

/-!
# Tests for spaces of lifts

* `nonempty_vertices_equiv`: the vertices are the lifts of `p` along `q`.
* `isEmpty_liftSpace_of_forall_ne`, `isEmpty_liftSpace_horn`: without a lift it has no vertex,
  as for the inclusion of a vertex of `Δ[1]`.
* `nonempty_obj_equiv_of_fst`: lifts along a projection `T ⊗ K ⟶ T` are families of maps to `K`.
* `exists_equiv_fibre`: it is the fibre of `X^S ⟶ T^S` over `p`.
* `exists_nonconstant_edge`: it has edges between distinct lifts.
* `restrict_app_val`, `restrict_vertex`, `restrict_id`, `restrict_comp`: restriction is
  precomposition and is functorial.
* `restrict_eq_mapOver_restrict`: along a map into the base it is restriction of sections.
-/

namespace Export.LiftSpaceSanity

open CategoryTheory SSet MonoidalCategory CartesianMonoidalCategory Simplicial Opposite

universe u

variable {S' S'' S T X K : SSet.{u}}

/-- A vertex of the space of lifts is a lift: the value on `S ⊗ Δ[0]` is pulled back from `S`. -/
noncomputable def vertexEquiv (p : S ⟶ T) (q : X ⟶ T) :
    (liftSpace p q) _⦋0⦌ ≃ {h : S ⟶ X // h ≫ q = p} where
  toFun h := ⟨lift (𝟙 S) (stdSimplex.isTerminalObj₀.from S) ≫ h.1, by
    rw [Category.assoc, h.2, lift_fst_assoc, Category.id_comp]⟩
  invFun h := ⟨fst S _ ≫ h.1, by rw [Category.assoc, h.2]⟩
  left_inv h := by
    refine Subtype.ext ?_
    change fst S _ ≫ lift (𝟙 S) (stdSimplex.isTerminalObj₀.from S) ≫ h.1 = h.1
    have e : fst S (Δ[0] : SSet.{u}) ≫ lift (𝟙 S) (stdSimplex.isTerminalObj₀.from S) = 𝟙 _ :=
      CartesianMonoidalCategory.hom_ext _ _ (by simp) (stdSimplex.isTerminalObj₀.hom_ext _ _)
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ h.1) e).trans (Category.id_comp _))
  right_inv h := Subtype.ext (by simp)

/-- The vertices of the space of lifts of `p` along `q` are the lifts of `p` along `q`. -/
theorem nonempty_vertices_equiv (p : S ⟶ T) (q : X ⟶ T) :
    Nonempty ((liftSpace p q) _⦋0⦌ ≃ {h : S ⟶ X // h ≫ q = p}) :=
  ⟨vertexEquiv p q⟩

/-- Without a lift of `p` along `q` the space of lifts has no vertex. -/
theorem isEmpty_liftSpace_of_forall_ne (p : S ⟶ T) (q : X ⟶ T) (h : ∀ g : S ⟶ X, g ≫ q ≠ p) :
    IsEmpty ((liftSpace p q) _⦋0⦌) :=
  ⟨fun z ↦ h _ (vertexEquiv p q z).2⟩

/-- The identity of `Δ[1]` has no lift along the inclusion of its initial vertex. -/
theorem isEmpty_liftSpace_horn :
    IsEmpty ((liftSpace (𝟙 (Δ[1] : SSet.{u})) Λ[1, (0 : Fin 2)].ι) _⦋0⦌) := by
  refine isEmpty_liftSpace_of_forall_ne _ _ fun g hg ↦ ?_
  have hm := (g.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1)).2
  rw [show (g.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1)).1 = stdSimplex.obj₀Equiv.symm 1 from
    congrArg (fun k ↦ k.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1)) hg, mem_horn_iff] at hm
  refine hm (Set.eq_univ_iff_forall.2 fun j ↦ ?_)
  fin_cases j
  · exact Or.inr rfl
  · exact Or.inl ⟨0, rfl⟩

/-- Lifts along the projection `T ⊗ K ⟶ T` are families of maps `S ⊗ Δ[n] ⟶ K`. -/
theorem nonempty_obj_equiv_of_fst (p : S ⟶ T) (n : SimplexCategoryᵒᵖ) :
    Nonempty ((liftSpace p (fst T K)).obj n ≃ (S ⊗ stdSimplex.obj n.unop ⟶ K)) :=
  ⟨{ toFun := fun h ↦ h.1 ≫ snd T K
     invFun := fun g ↦ ⟨lift (fst S _ ≫ p) g, lift_fst _ _⟩
     left_inv := fun h ↦ Subtype.ext
       (CartesianMonoidalCategory.hom_ext _ _ (by simp [← h.2]) (by simp))
     right_inv := fun g ↦ by simp }⟩

/-- The space of maps from the point to `Δ[1]` has an edge between two different maps. -/
theorem exists_nonconstant_edge :
    ∃ e : (liftSpace (toUnit (Δ[0] : SSet.{u})) (toUnit (Δ[1] : SSet.{u}))) _⦋1⦌,
      (liftSpace (toUnit (Δ[0] : SSet.{u})) (toUnit (Δ[1] : SSet.{u}))).δ 1 e ≠
        (liftSpace (toUnit (Δ[0] : SSet.{u})) (toUnit (Δ[1] : SSet.{u}))).δ 0 e := by
  refine ⟨⟨snd _ _, toUnit_unique _ _⟩, fun h ↦ ?_⟩
  have h' := congrArg (fun z ↦ (z.app (op ⦋0⦌))
    ((stdSimplex.obj₀Equiv.symm 0, stdSimplex.obj₀Equiv.symm 0) :
      (Δ[0] ⊗ Δ[0] : SSet.{u}) _⦋0⦌)) (congrArg Subtype.val h)
  exact absurd (congrArg stdSimplex.obj₀Equiv h') (by decide)

/-- A family of lifts is the same as a family in `X^S` over the point `p` of `T^S`: the space of
lifts is the fibre of `X^S ⟶ T^S` over `p`. -/
theorem exists_equiv_fibre (p : S ⟶ T) (q : X ⟶ T) (n : SimplexCategoryᵒᵖ) :
    ∃ e : (liftSpace p q).obj n ≃ {g : stdSimplex.obj n.unop ⟶ (ihom S).obj X //
        g ≫ (ihom S).map q = MonoidalClosed.curry (fst S _ ≫ p)},
      ∀ h, (e h).1 = MonoidalClosed.curry h.1 :=
  ⟨{ toFun := fun h ↦ ⟨MonoidalClosed.curry h.1, by
        rw [← MonoidalClosed.curry_natural_right, h.2]⟩
     invFun := fun g ↦ ⟨MonoidalClosed.uncurry g.1, by
        rw [← MonoidalClosed.uncurry_natural_right, g.2, MonoidalClosed.uncurry_curry]⟩
     left_inv := fun h ↦ Subtype.ext (MonoidalClosed.uncurry_curry _)
     right_inv := fun g ↦ Subtype.ext (MonoidalClosed.curry_uncurry _) }, fun _ ↦ rfl⟩

/-- Restriction of lifts is precomposition. -/
theorem restrict_app_val (v : S' ⟶ S) (p : S ⟶ T) (q : X ⟶ T) (n : SimplexCategoryᵒᵖ)
    (h : (liftSpace p q).obj n) :
    ((liftSpace.restrict v p q).app n h).1 = (v ▷ _) ≫ h.1 := rfl

/-- On vertices restriction takes a lift `h` to `v ≫ h`. -/
theorem restrict_vertex (v : S' ⟶ S) (p : S ⟶ T) (q : X ⟶ T) (h : (liftSpace p q) _⦋0⦌) :
    (vertexEquiv (v ≫ p) q ((liftSpace.restrict v p q).app _ h)).1 =
      v ≫ (vertexEquiv p q h).1 := by
  change lift (𝟙 S') (stdSimplex.isTerminalObj₀.from S') ≫ (v ▷ _) ≫ h.1 =
    v ≫ lift (𝟙 S) (stdSimplex.isTerminalObj₀.from S) ≫ h.1
  have e : lift (𝟙 S') (stdSimplex.isTerminalObj₀.from S') ≫ (v ▷ (Δ[0] : SSet.{u})) =
      v ≫ lift (𝟙 S) (stdSimplex.isTerminalObj₀.from S) :=
    CartesianMonoidalCategory.hom_ext _ _ (by simp) (stdSimplex.isTerminalObj₀.hom_ext _ _)
  exact (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ h.1) e).trans (Category.assoc _ _ _))

/-- Restriction along the identity changes nothing. -/
theorem restrict_id (p : S ⟶ T) (q : X ⟶ T) (n : SimplexCategoryᵒᵖ) (h : (liftSpace p q).obj n) :
    ((liftSpace.restrict (𝟙 S) p q).app n h).1 = h.1 := by
  rw [restrict_app_val, id_whiskerRight, Category.id_comp]

/-- Restricting along `v` and then along `w` is restricting along `w ≫ v`. -/
theorem restrict_comp (w : S'' ⟶ S') (v : S' ⟶ S) (p : S ⟶ T) (q : X ⟶ T)
    (n : SimplexCategoryᵒᵖ) (h : (liftSpace p q).obj n) :
    ((liftSpace.restrict w (v ≫ p) q).app n ((liftSpace.restrict v p q).app n h)).1 =
      ((liftSpace.restrict (w ≫ v) p q).app n h).1 := by
  rw [restrict_app_val, restrict_app_val, restrict_app_val, comp_whiskerRight, Category.assoc]

/-- Along a map into the base, restriction of lifts of the identity is restriction of sections. -/
theorem restrict_eq_mapOver_restrict (p : S ⟶ T) (q : X ⟶ T) (n : SimplexCategoryᵒᵖ)
    (h : (liftSpace (𝟙 T) q).obj n) :
    ((liftSpace.restrict p (𝟙 T) q).app n h).1 =
      ((InfinityCat.mapOver.restrict p q).app n h).1 := rfl

end Export.LiftSpaceSanity
