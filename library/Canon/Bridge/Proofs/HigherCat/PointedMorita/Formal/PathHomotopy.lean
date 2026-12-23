import Canon.Lemmas.HigherCat.InvertibleArrow

/-!
# Path components of homotopy fibre products

Two points of a homotopy fibre product with the same projections lie in one path component when
their paths are the two sides at time `0` of a square whose two sides at time `1` are constant (`HigherCat.π₀_mk_eq_of_square`).  A
point can be moved to any points in the path components of its projections
(`HigherCat.exists_point_of_π₀_eq`).
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
  HomotopicalAlgebra SSet.modelCategoryQuillen

namespace HigherCat

/-- The two ends of a map from the interval lie in one path component. -/
theorem π₀_mk_intervalVertex_comp {K : SSet.{u}} (σ : Δ[1] ⟶ K) (i j : Fin 2) :
    SSet.π₀.mk (SSet.yonedaEquiv (intervalVertex i ≫ σ)) =
      SSet.π₀.mk (SSet.yonedaEquiv (intervalVertex j ≫ σ)) := by
  rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, ← SSet.mapπ₀_mk, ← SSet.mapπ₀_mk]
  exact congrArg _ (Subsingleton.elim _ _)

/-- A path starting at the image of a point lifts along a Kan fibration. -/
theorem exists_path_lift {E B : SSet.{u}} (p : E ⟶ B) [Fibration p] (e : Δ[0] ⟶ E)
    (β : Δ[1] ⟶ B) (h : intervalVertex 0 ≫ β = e ≫ p) :
    ∃ γ : Δ[1] ⟶ E, intervalVertex 0 ≫ γ = e ∧ γ ≫ p = β := by
  obtain ⟨c, hc⟩ := exists_comp_hornOne_ι_eq_const (Δ[0] : SSet.{u}) 0
  have hlp : HasLiftingProperty (SSet.horn.{u} 1 0).ι p :=
    SSet.anodyneExtensions.horn_ι (0 : Fin 2) _
      ((HomotopicalAlgebra.fibration_iff _).1 inferInstance)
  let t : (Λ[1, 0] : SSet.{u}) ⟶ E := SSet.stdSimplex.isTerminalObj₀.from _ ≫ e
  have hι : (SSet.horn.{u} 1 0).ι =
      SSet.stdSimplex.isTerminalObj₀.from _ ≫ intervalVertex 0 := by
    refine Eq.trans ?_ (congrArg (SSet.stdSimplex.isTerminalObj₀.from _ ≫ ·) hc)
    refine Eq.trans ?_ (Category.assoc _ _ _)
    exact Eq.symm ((congrArg (· ≫ _) (hornOne_hom_ext 0 _ _)).trans (Category.id_comp _))
  have sq : CommSq t (SSet.horn.{u} 1 0).ι p β :=
    ⟨by rw [hι, Category.assoc, Category.assoc, h]⟩
  refine ⟨sq.lift, ?_, sq.fac_right⟩
  have := congrArg (c ≫ ·) sq.fac_left
  rw [← Category.assoc, hc] at this
  exact this.trans ((Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ e) (SSet.stdSimplex.isTerminalObj₀.hom_ext _ (𝟙 _))).trans
      (Category.id_comp e)))

variable {X Y Z : SSet.{u}} {f : X ⟶ Z} {g : Y ⟶ Z}

/-- A point of a homotopy fibre product lies in the path component of a point over any points in
the path components of its projections. -/
theorem exists_point_of_π₀_eq [SSet.KanComplex X] [SSet.KanComplex Y]
    [SSet.KanComplex Z] (P : Δ[0] ⟶ hoPullback f g) (a : X _⦋0⦌) (b : Y _⦋0⦌)
    (ha : SSet.π₀.mk (SSet.yonedaEquiv (P ≫ hoPullback.fst f g)) = SSet.π₀.mk a)
    (hb : SSet.π₀.mk (SSet.yonedaEquiv (P ≫ hoPullback.snd f g)) = SSet.π₀.mk b) :
    ∃ P' : Δ[0] ⟶ hoPullback f g, P' ≫ hoPullback.fst f g = SSet.const a ∧
      P' ≫ hoPullback.snd f g = SSet.const b ∧
      SSet.π₀.mk (SSet.yonedaEquiv P') = SSet.π₀.mk (SSet.yonedaEquiv P) := by
  obtain ⟨α⟩ := nonempty_edge_of_π₀_mk_eq _ ha
  obtain ⟨β⟩ := nonempty_edge_of_π₀_mk_eq _ hb
  have := fibration_hoPullback_fst_snd f g
  obtain ⟨γ, hγ₀, hγ⟩ := exists_path_lift (lift (hoPullback.fst f g) (hoPullback.snd f g)) P
    (lift (SSet.yonedaEquiv.symm α.edge) (SSet.yonedaEquiv.symm β.edge))
    (by rw [comp_lift, comp_lift, intervalVertex_zero_comp_edge, intervalVertex_zero_comp_edge,
      ← eq_const_yonedaEquiv, ← eq_const_yonedaEquiv])
  have h₁ := congrArg (· ≫ fst X Y) hγ
  have h₂ := congrArg (· ≫ snd X Y) hγ
  simp only [Category.assoc, lift_fst, lift_snd] at h₁ h₂
  refine ⟨intervalVertex 1 ≫ γ, ?_, ?_, ?_⟩
  · rw [Category.assoc, h₁, intervalVertex_one_comp_edge]
  · rw [Category.assoc, h₂, intervalVertex_one_comp_edge]
  · rw [π₀_mk_intervalVertex_comp γ 1 0, hγ₀]

/-- A restriction of a family of paths given by a map on the square. -/
theorem intervalVertex_comp_curry_ofHom (L : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ Z) (i : Fin 2) :
    intervalVertex i ≫ MonoidalClosed.curry L = pathSpace.ofHom
      (lift (𝟙 _) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm i)) ≫ L) := by
  rw [← MonoidalClosed.curry_natural_left, pathSpace.ofHom, whiskerLeft_intervalVertex,
    Category.assoc]

/-- The ends of a family of paths given by a map on the square. -/
theorem curry_comp_ev (L : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ Z) (i : Fin 2) :
    MonoidalClosed.curry L ≫ pathSpace.ev Z i =
      lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm i)) (𝟙 _) ≫ L := by
  rw [pathSpace.comp_ev, MonoidalClosed.uncurry_curry, pathSpace.incl]

/-- Let `M` be a square in the base whose sides at time `1` are constant at the image of `b`.
Then the two points over `a` and `b` with its other two sides as paths lie in one path component
of the homotopy fibre product. -/
theorem π₀_mk_eq_of_square (M : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ Z) (P P' : Δ[0] ⟶ hoPullback f g)
    (hfst : P' ≫ hoPullback.fst f g = P ≫ hoPullback.fst f g)
    (hsnd : P' ≫ hoPullback.snd f g = P ≫ hoPullback.snd f g)
    (hP : P ≫ hoPullback.path f g = pathSpace.ofHom
      (lift (𝟙 _) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)) ≫ M))
    (hP' : P' ≫ hoPullback.path f g = pathSpace.ofHom
      (lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫ M))
    (hM : lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1)) (𝟙 _) ≫ M =
      SSet.stdSimplex.isTerminalObj₀.from _ ≫ (P ≫ hoPullback.snd f g) ≫ g)
    (hM' : lift (𝟙 _) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1)) ≫ M =
      SSet.stdSimplex.isTerminalObj₀.from _ ≫ (P ≫ hoPullback.snd f g) ≫ g) :
    SSet.π₀.mk (SSet.yonedaEquiv P) = SSet.π₀.mk (SSet.yonedaEquiv P') := by
  -- both paths are joined to the diagonal of the square
  let L := lift intervalMin (fst (Δ[1] : SSet.{u}) Δ[1]) ≫ M
  let L' := lift (fst (Δ[1] : SSet.{u}) Δ[1]) intervalMin ≫ M
  have h₀ : lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0))
        (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)) ≫ M =
      SSet.stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u}) ≫ (P ≫ hoPullback.fst f g) ≫ f := by
    have hv₀ : SSet.stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u}) ≫ intervalVertex 0 =
      SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0) := SSet.comp_const _ _
    rw [Category.assoc, hoPullback.condition₀, reassoc_of% hP, pathSpace.ofHom_ev,
      reassoc_of% hv₀, comp_lift_assoc, SSet.comp_const, Category.comp_id]
  let e (K : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ Z)
      (k₀ : (SSet.stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u}) ≫ (P ≫ hoPullback.fst f g)) ≫
        f = MonoidalClosed.curry K ≫ pathSpace.ev Z 0)
      (k₁ : (SSet.stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u}) ≫ (P ≫ hoPullback.snd f g)) ≫
        g = MonoidalClosed.curry K ≫ pathSpace.ev Z 1) : Δ[1] ⟶ hoPullback f g :=
    hoPullback.mk _ _ _ k₀ k₁
  have hv : ∀ (i : Fin 2) (A : SSet.{u}) (m : Δ[0] ⟶ A),
      intervalVertex i ≫ SSet.stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u}) ≫ m = m :=
    fun i A m => by
      rw [← Category.assoc, SSet.stdSimplex.isTerminalObj₀.hom_ext
        (intervalVertex i ≫ SSet.stdSimplex.isTerminalObj₀.from _) (𝟙 _), Category.id_comp]
  let E := e L
    (by rw [curry_comp_ev, comp_lift_assoc, lift_fst, lift_const_zero_id_intervalMin, h₀,
      Category.assoc])
    (by rw [curry_comp_ev, comp_lift_assoc, lift_fst, lift_const_one_id_intervalMin, hM',
      Category.assoc])
  let E' := e L'
    (by rw [curry_comp_ev, comp_lift_assoc, lift_fst, lift_const_zero_id_intervalMin, h₀,
      Category.assoc])
    (by rw [curry_comp_ev, comp_lift_assoc, lift_fst, lift_const_one_id_intervalMin, hM,
      Category.assoc])
  have hE₀ : intervalVertex 0 ≫ E = P' := by
    refine hoPullback.hom_ext ?_ ?_ ?_
    · simp only [E, e, Category.assoc, hoPullback.mk_fst, hv, hfst]
    · simp only [E, e, Category.assoc, hoPullback.mk_snd, hv, hsnd]
    · simp only [E, e, Category.assoc, hoPullback.mk_path, intervalVertex_comp_curry_ofHom, L,
        comp_lift_assoc, lift_fst, lift_id_const_zero_intervalMin, hP']
  have hE'₀ : intervalVertex 0 ≫ E' = P := by
    refine hoPullback.hom_ext ?_ ?_ ?_
    · simp only [E', e, Category.assoc, hoPullback.mk_fst, hv]
    · simp only [E', e, Category.assoc, hoPullback.mk_snd, hv]
    · simp only [E', e, Category.assoc, hoPullback.mk_path, intervalVertex_comp_curry_ofHom, L',
        comp_lift_assoc, lift_fst, lift_id_const_zero_intervalMin, hP]
  have hE₁ : intervalVertex 1 ≫ E = intervalVertex 1 ≫ E' := by
    refine hoPullback.hom_ext ?_ ?_ ?_
    · simp only [E, E', e, Category.assoc, hoPullback.mk_fst, hv]
    · simp only [E, E', e, Category.assoc, hoPullback.mk_snd, hv]
    · simp only [E, E', e, Category.assoc, hoPullback.mk_path, intervalVertex_comp_curry_ofHom, L, L',
        comp_lift_assoc, lift_fst, lift_id_const_one_intervalMin]
  rw [← hE'₀, ← hE₀, π₀_mk_intervalVertex_comp E' 0 1, ← hE₁, π₀_mk_intervalVertex_comp E 1 0]

end HigherCat
