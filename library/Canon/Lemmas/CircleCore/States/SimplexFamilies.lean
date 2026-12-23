/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.CircleCore.States.Homotopies

/-!
# Maps that depend on the points of a contractible space

If all simplices with given corners in a set `C` are given, then maps of simplicial spaces that
depend on a point of `C` induce isomorphic functors, and these isomorphisms compose.
-/

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory HigherCat
  HigherCat.NUpleSimplicialSpace

noncomputable section

namespace AdditionalLemmas.CircleCore

variable {W Y : NUpleSimplicialSpace.{0} 1}

/-- The functor of a composite on morphisms. -/
theorem hoCat_map_comp_map {V : NUpleSimplicialSpace.{0} 1} (g : V ⟶ W) (h : W ⟶ Y) {c c' : hoCat V}
    (f : c ⟶ c') : (hoCat.map (g ≫ h)).map f = (hoCat.map h).map ((hoCat.map g).map f) := by
  exact (Functor.congr_hom (hoCat.map_comp g h) f).trans
    ((Category.id_comp _).trans (Category.comp_id _))

/-- The ends of the path that an object runs through. -/
theorem vertex_comp_pathOf_objMap {H : W ⟶ pathUple Y} {i : Fin 2} {a : W ⟶ Y}
    (h : H ≫ pathUple.ev Y i = a) (w : W.Obj) : intervalVertex i ≫
      pathOf (Z := Y.obj (op (zeroIndex 1))) (objMap H w) = SSet.const (objMap a w) :=
  (vertex_comp_pathOf _ i).trans (congrArg (fun g => SSet.const (objMap g w)) h)

/-- **Homotopic maps induce isomorphic functors.** -/
def homotopyIso (H : W ⟶ pathUple Y) {a b : W ⟶ Y} (h₀ : H ≫ pathUple.ev Y 0 = a)
    (h₁ : H ≫ pathUple.ev Y 1 = b) : hoCat.map a ≅ hoCat.map b :=
  NatIso.ofComponents (fun c => @asIso _ _ _ _ (pathHom (X := Y) (pathOf (objMap H c.as))
      (vertex_comp_pathOf_objMap h₀ c.as) (vertex_comp_pathOf_objMap h₁ c.as))
      (isIso_pathHom _ _ _)) fun {c c'} f => by
    subst h₀ h₁
    have h := (endsIso Y).hom.naturality ((hoCat.map H).map f)
    rw [hoCat_map_comp_map, hoCat_map_comp_map]
    exact h

/-- The path that a map from a cylinder gives. -/
theorem pathOf_curry {X Z : SSet.{0}} (g : Δ[1] ⊗ X ⟶ Z) (w : X _⦋0⦌) :
    pathOf ((MonoidalClosed.curry g).app _ w) = lift (𝟙 _) (SSet.const w) ≫ g := by
  have e : lift (𝟙 Δ[1]) (SSet.const w ≫ MonoidalClosed.curry g) =
      lift (𝟙 _) (SSet.const w) ≫ Δ[1] ◁ MonoidalClosed.curry g := by
    ext : 1 <;> simp only [lift_fst, lift_snd, Category.assoc, whiskerLeft_fst, whiskerLeft_snd,
      lift_snd_assoc]
  rw [pathOf, ← SSet.const_comp, e, Category.assoc, ← MonoidalClosed.uncurry_eq,
    MonoidalClosed.uncurry_curry]

variable (W) in
/-- The map of cylinders over simplices that a map of simplices gives. -/
def simplexAct {l l' : ℕ} (θ : ⦋l'⦌ ⟶ ⦋l⦌) :
    W ⋙ tensorLeft (Δ[l'] : SSet.{0}) ⟶ W ⋙ tensorLeft Δ[l] where
  app K := SSet.stdSimplex.map θ ▷ W.obj K
  naturality _ _ _ := whisker_exchange _ _

/-- **Maps from `W` to `Y` that depend on a point of `C`**, with all simplices of such maps. -/
structure SimplexFamily (C : Type*) (W Y : NUpleSimplicialSpace.{0} 1) where
  /-- The simplex with given corners. -/
  map {l : ℕ} (u : Fin (l + 1) → C) : W ⋙ tensorLeft (Δ[l] : SSet.{0}) ⟶ Y
  face {l : ℕ} (u : Fin (l + 2) → C) (i : Fin (l + 2)) :
    simplexAct W (SimplexCategory.δ i) ≫ map u = map (u ∘ i.succAbove)

namespace SimplexFamily

variable {C : Type*} (F : SimplexFamily C W Y)

/-- The map of a point of `C`. -/
def obj (c : C) : W ⟶ Y where
  app K := lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫
    (F.map fun _ : Fin 1 => c).app K
  naturality K K' φ := by
    rw [Category.assoc, ← (F.map _).naturality, ← Category.assoc, ← Category.assoc]
    refine congrArg (· ≫ _) ?_
    ext : 1 <;> simp [SSet.comp_const]

/-- The homotopy between two of these maps. -/
def path (c c' : C) : W ⟶ pathUple Y where
  app K := MonoidalClosed.curry ((F.map ![c, c']).app K)
  naturality _ _ φ := (MonoidalClosed.curry_natural_left _ _).symm.trans ((congrArg
    MonoidalClosed.curry ((F.map _).naturality φ)).trans (MonoidalClosed.curry_natural_right _ _))

theorem path_ev (c c' : C) (i : Fin 2) : F.path c c' ≫ pathUple.ev Y i = F.obj (![c, c'] i) := by
  ext K : 2
  have h : pathSpace.incl (W.obj K) i ≫ (F.map ![c, c']).app K =
      lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫
        (simplexAct W (SimplexCategory.δ i.rev) ≫ F.map ![c, c']).app K := by
    rw [NatTrans.comp_app, ← Category.assoc]
    refine congrArg (· ≫ _) ?_
    have e : (SSet.stdSimplex.map (SimplexCategory.δ i.rev)).app (op ⦋0⦌)
        (SSet.stdSimplex.obj₀Equiv.symm 0) = (SSet.stdSimplex.obj₀Equiv.symm i : Δ[1] _⦋0⦌) :=
      SSet.stdSimplex.objEquiv.injective (by fin_cases i <;> ext j : 3 <;> fin_cases j <;> rfl)
    ext : 1
    · simp only [pathSpace.incl, simplexAct, lift_fst, Category.assoc, whiskerRight_fst,
        lift_fst_assoc, SSet.const_comp]
      exact congrArg SSet.const e.symm
    · simp [pathSpace.incl, simplexAct]
  refine (pathSpace.comp_ev _ i).trans ((congrArg (_ ≫ ·) (MonoidalClosed.uncurry_curry _)).trans
    (h.trans ?_))
  rw [F.face]
  have e : (![c, c'] ∘ i.rev.succAbove : Fin 1 → C) = fun _ => ![c, c'] i := funext fun j => by
    fin_cases i <;> fin_cases j <;> rfl
  rw [e]
  rfl

/-- The path that an object of `W` runs through. -/
theorem pathOf_path (c c' : C) (w : W.Obj) :
    pathOf (Z := Y.obj (op (zeroIndex 1))) (objMap (F.path c c') w) =
      lift (𝟙 _) (SSet.const w) ≫ (F.map ![c, c']).app (op (zeroIndex 1)) :=
  pathOf_curry _ _

/-- **The functors of two points of `C` are isomorphic.** -/
def iso (c c' : C) : hoCat.map (F.obj c) ≅ hoCat.map (F.obj c') :=
  homotopyIso (F.path c c') (F.path_ev c c' 0) (F.path_ev c c' 1)

/-- **These isomorphisms compose.** -/
theorem iso_trans (c c' c'' : C) : F.iso c c' ≪≫ F.iso c' c'' = F.iso c c'' := by
  ext w
  have h (i : Fin 3) {d d' : C} (hd : ![c, c', c''] ∘ i.succAbove = ![d, d']) :
      SSet.stdSimplex.map (SimplexCategory.δ i) ≫
        lift (𝟙 Δ[2]) (SSet.const w.as) ≫ (F.map ![c, c', c'']).app (op (zeroIndex 1)) =
      pathOf (Z := Y.obj (op (zeroIndex 1))) (objMap (F.path d d') w.as) := by
    refine Eq.trans ?_ (F.pathOf_path d d' w.as).symm
    rw [← hd, ← F.face, NatTrans.comp_app, ← Category.assoc, ← Category.assoc]
    refine congrArg (· ≫ _) ?_
    ext : 1
    · simp [simplexAct]
    · simp only [simplexAct, lift_snd, Category.assoc, whiskerRight_snd]
      exact SSet.comp_const _ _
  exact pathHom_comp_pathHom_of_triangle _
    (h 2 (d := c) (d' := c') (funext fun j => by fin_cases j <;> rfl))
    (h 0 (d := c') (d' := c'') (funext fun j => by fin_cases j <;> rfl))
    (h 1 (d := c) (d' := c'') (funext fun j => by fin_cases j <;> rfl))
    (vertex_comp_pathOf_objMap (F.path_ev _ _ 0) _) (vertex_comp_pathOf_objMap (F.path_ev _ _ 1) _)
    (vertex_comp_pathOf_objMap (F.path_ev _ _ 0) _) (vertex_comp_pathOf_objMap (F.path_ev _ _ 1) _)
    (vertex_comp_pathOf_objMap (F.path_ev _ _ 0) _) (vertex_comp_pathOf_objMap (F.path_ev _ _ 1) _)

end SimplexFamily

end AdditionalLemmas.CircleCore

end
