/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.HigherCat.EdgeImage
import Canon.Lemmas.HigherCat.EdgeNaturality

/-!
# Morphisms of paths of objects

In the homotopy category of a simplicial space, without a Segal condition, a path of objects is an
isomorphism. A square of objects gives a commuting square and a triangle a composite.

## Main definitions and results

* `AdditionalLemmas.CircleCore.pathHom`, `AdditionalLemmas.CircleCore.isIso_pathHom`
* `AdditionalLemmas.CircleCore.homOfEdge_comp_pathHom`: a path of arrows gives a commuting square.
* `AdditionalLemmas.CircleCore.pathHom_comp_pathHom_of_square`
* `AdditionalLemmas.CircleCore.pathHom_comp_pathHom_of_triangle`
* `AdditionalLemmas.CircleCore.map_pathHom`: maps of simplicial spaces send paths to paths.
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory HigherCat
  HigherCat.NUpleSimplicialSpace

noncomputable section

namespace AdditionalLemmas.CircleCore

variable {X Y : NUpleSimplicialSpace.{u} 1} {a b c d : X.Obj}

variable (X) in
/-- The objects are the points of the level zero. -/
abbrev levelZero : X.obj (op (zeroIndex 1)) ⟶ X.zeroSlice _⦋0⦌ :=
  X.map (toZero ((consFunctor 0).obj (⦋0⦌, zeroIndex 0))).op

/-- The ends of a path at the level zero. -/
theorem vertex_comp_levelZero {γ : Δ[1] ⟶ X.obj (op (zeroIndex 1))} {i : Fin 2}
    (h : intervalVertex i ≫ γ = SSet.const a) :
    intervalVertex i ≫ γ ≫ levelZero X = SSet.const (X.objZero a) :=
  (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ levelZero X) h).trans (SSet.const_comp _ _))

/-- The morphism of a path of objects. -/
def pathHom (γ : Δ[1] ⟶ X.obj (op (zeroIndex 1))) (h₀ : intervalVertex 0 ≫ γ = SSet.const a)
    (h₁ : intervalVertex 1 ≫ γ = SSet.const b) : hoCat.mk a ⟶ hoCat.mk b :=
  hoCat.pathClass (γ ≫ levelZero X) (vertex_comp_levelZero h₀) (vertex_comp_levelZero h₁)

/-- The morphism of a path of objects is an isomorphism. -/
theorem isIso_pathHom (γ : Δ[1] ⟶ X.obj (op (zeroIndex 1)))
    (h₀ : intervalVertex 0 ≫ γ = SSet.const a) (h₁ : intervalVertex 1 ≫ γ = SSet.const b) :
    IsIso (pathHom γ h₀ h₁) :=
  hoCat.isIso_pathClass _ _ _

/-- The morphism of a constant path is the identity. -/
theorem pathHom_const (h₀ : intervalVertex 0 ≫ (SSet.const a : Δ[1] ⟶ _) = SSet.const a)
    (h₁ : intervalVertex 1 ≫ (SSet.const a : Δ[1] ⟶ _) = SSet.const a) :
    pathHom (X := X) (SSet.const a) h₀ h₁ = 𝟙 (hoCat.mk a) := by
  refine Eq.trans ?_ (hoCat.pathClass_const a (SSet.comp_const _ _) (SSet.comp_const _ _))
  unfold pathHom
  congr 1
  exact SSet.const_comp _ _

/-- **A path of arrows gives a commuting square.** -/
theorem homOfEdge_comp_pathHom {e e' : (X.zeroSlice _⦋1⦌) _⦋0⦌}
    (γ : Δ[1] ⟶ X.zeroSlice _⦋1⦌) (hγ₀ : intervalVertex 0 ≫ γ = SSet.const e)
    (hγ₁ : intervalVertex 1 ≫ γ = SSet.const e') (σ τ : Δ[1] ⟶ X.obj (op (zeroIndex 1)))
    (hσ₀ : intervalVertex 0 ≫ σ = SSet.const a) (hσ₁ : intervalVertex 1 ≫ σ = SSet.const c)
    (hτ₀ : intervalVertex 0 ≫ τ = SSet.const b) (hτ₁ : intervalVertex 1 ≫ τ = SSet.const d)
    (hσ : γ ≫ X.zeroSlice.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op = σ ≫ levelZero X)
    (hτ : γ ≫ X.zeroSlice.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op = τ ≫ levelZero X)
    (hs : edgeSource X.zeroSlice e = X.objZero a) (ht : edgeTarget X.zeroSlice e = X.objZero b)
    (hs' : edgeSource X.zeroSlice e' = X.objZero c)
    (ht' : edgeTarget X.zeroSlice e' = X.objZero d) :
    hoCat.homOfEdge e hs ht ≫ pathHom τ hτ₀ hτ₁ =
      pathHom σ hσ₀ hσ₁ ≫ hoCat.homOfEdge e' hs' ht' :=
  hoCat.homOfEdge_comp_pathClass hγ₀ hγ₁ hσ hτ _ _ _ _ _ _ _ _

section Squares

variable {p p' q q' : Δ[1] ⟶ X.zeroSlice _⦋0⦌}

/-- The class of an arrow with paths is constant along a path of arrows with squares of paths. -/
theorem spanClass_eq_of_squares {A : Δ[1] ⟶ X.zeroSlice _⦋1⦌} {e e' : (X.zeroSlice _⦋1⦌) _⦋0⦌}
    (h₀ : intervalVertex 0 ≫ A = SSet.const e) (h₁ : intervalVertex 1 ≫ A = SSet.const e')
    {P Q : Δ[1] ⊗ Δ[1] ⟶ X.zeroSlice _⦋0⦌}
    (hP₀ : pathSpace.incl _ 0 ≫ P = A ≫ X.zeroSlice.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
    (hQ₀ : pathSpace.incl _ 0 ≫ Q = A ≫ X.zeroSlice.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op)
    (hP₁ : pathSpace.incl _ 1 ≫ P = SSet.const (X.objZero a))
    (hQ₁ : pathSpace.incl _ 1 ≫ Q = SSet.const (X.objZero b))
    (hp : lift (𝟙 _) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)) ≫ P = p)
    (hq : lift (𝟙 _) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)) ≫ Q = q)
    (hp' : lift (𝟙 _) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1)) ≫ P = p')
    (hq' : lift (𝟙 _) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1)) ≫ Q = q')
    (k₀ k₁ l₀ l₁ m₀ m₁ n₀ n₁) :
    hoCat.spanClass (x := a) (y := b) e p q k₀ k₁ l₀ l₁ =
      hoCat.spanClass e' p' q' m₀ m₁ n₀ n₁ := by
  subst hp hq hp' hq'
  let E : Δ[1] ⟶ mapSpace X.zeroSlice (X.objZero a) (X.objZero b) :=
    hoPullback.mk A (SSet.stdSimplex.isTerminalObj₀.from Δ[1]) (MonoidalClosed.curry (lift P Q))
      (by rw [pathSpace.comp_ev, MonoidalClosed.uncurry_curry, comp_lift, comp_lift, hP₀, hQ₀])
      (by
        rw [pathSpace.comp_ev, MonoidalClosed.uncurry_curry, comp_lift, comp_lift, hP₁, hQ₁,
          SSet.comp_const, SSet.comp_const])
  have hE {i : Fin 2} {f : (X.zeroSlice _⦋1⦌) _⦋0⦌} (h : intervalVertex i ≫ A = SSet.const f)
      (r₀ r₁ s₀ s₁) : intervalVertex i ≫ E = mapSpace.pathPoint X.zeroSlice f
        (lift (𝟙 _) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm i)) ≫ P)
        (lift (𝟙 _) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm i)) ≫ Q) r₀ r₁ s₀ s₁ := by
    refine (hoPullback.comp_mk _ _ _ _ _ _).trans (hoPullback.mk_congr _ _ h
      (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _) ?_)
    rw [← comp_lift, ← MonoidalClosed.curry_natural_left, pathSpace.ofHom, intervalVertex,
      whiskerLeft_intervalVertex, Category.assoc]
  exact hoCat.pointClass_eq_of_edge E (hE h₀ _ _ _ _) (hE h₁ _ _ _ _)

/-- A square of objects with one constant side composes the morphisms of two sides. -/
theorem pathHom_comp_pathHom_of_constant_side (S : Δ[1] ⊗ Δ[1] ⟶ X.obj (op (zeroIndex 1)))
    {l t r : Δ[1] ⟶ X.obj (op (zeroIndex 1))} (hl : pathSpace.incl _ 0 ≫ S = l)
    (ht : lift (𝟙 Δ[1]) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1)) ≫ S = t)
    (hr : lift (𝟙 Δ[1]) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)) ≫ S = r)
    (hc : pathSpace.incl _ 1 ≫ S = SSet.const c) (hl₀ : intervalVertex 0 ≫ l = SSet.const a)
    (hl₁ : intervalVertex 1 ≫ l = SSet.const b) (ht₀ : intervalVertex 0 ≫ t = SSet.const b)
    (ht₁ : intervalVertex 1 ≫ t = SSet.const c) (hr₀ : intervalVertex 0 ≫ r = SSet.const a)
    (hr₁ : intervalVertex 1 ≫ r = SSet.const c) :
    pathHom l hl₀ hl₁ ≫ pathHom t ht₀ ht₁ = pathHom r hr₀ hr₁ := by
  have d := δ_σ_σ (X := X.zeroSlice) (X.objZero a)
  have s {p : Δ[1] ⟶ X.zeroSlice _⦋0⦌} (h : intervalVertex 0 ≫ p = SSet.const (X.objZero a)) :
      intervalVertex 0 ≫ p =
        SSet.const (edgeSource X.zeroSlice ((X.zeroSlice.σ 0).app (op ⦋0⦌) (X.objZero a))) := by
    rw [h, mapSpace.edgeSource_σ]
  have e {p : Δ[1] ⟶ X.zeroSlice _⦋0⦌} (h : intervalVertex 0 ≫ p = SSet.const (X.objZero a)) :
      intervalVertex 0 ≫ p =
        SSet.const (edgeTarget X.zeroSlice ((X.zeroSlice.σ 0).app (op ⦋0⦌) (X.objZero a))) := by
    rw [h, mapSpace.edgeTarget_σ]
  have hl₀' := vertex_comp_levelZero hl₀
  have hl₁' := vertex_comp_levelZero hl₁
  have hc' : (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1) : Δ[1] ⟶ Δ[1]) ≫ l ≫ levelZero X =
      SSet.const (X.objZero b) := by
    have := congrArg (SSet.stdSimplex.isTerminalObj₀.from Δ[1] ≫ ·) hl₁'
    simpa only [← Category.assoc, intervalVertex, SSet.comp_const] using this
  refine Eq.trans (congrArg (pathHom l hl₀ hl₁ ≫ ·) ?_) (hoCat.spanClass_comp _ (d 2) (d 0) (d 1)
    (SSet.const (X.objZero a)) (l ≫ levelZero X) (r ≫ levelZero X) _ _ _ _
    (s hl₀') (e (vertex_comp_levelZero hr₀)) (vertex_comp_levelZero hr₁) _ _)
  refine (spanClass_eq_of_squares (A := (l ≫ levelZero X) ≫ X.zeroSlice.σ 0)
    (P := intervalMax ≫ l ≫ levelZero X) (Q := S ≫ levelZero X) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    _ _ _ _ _ _ _ _).symm
  · rw [← Category.assoc, hl₀', SSet.const_comp]
  · rw [← Category.assoc, hl₁', SSet.const_comp]
  · rw [pathSpace.incl, reassoc_of% lift_const_zero_id_intervalMax, Category.assoc (_ ≫ _),
      σ_comp_map_const, Category.comp_id]
  · rw [← Category.assoc, hl, Category.assoc (_ ≫ _), σ_comp_map_const, Category.comp_id]
  · rw [pathSpace.incl, reassoc_of% lift_const_one_id_intervalMax, hc']
  · rw [← Category.assoc, hc]
    exact SSet.const_comp _ _
  · rw [reassoc_of% lift_id_const_zero_intervalMax]
  · rw [← Category.assoc, hr]
  · rw [reassoc_of% lift_id_const_one_intervalMax, hc']
  · rw [← Category.assoc, ht]

/-- **A square of objects gives a commuting square.** -/
theorem pathHom_comp_pathHom_of_square (S : Δ[1] ⊗ Δ[1] ⟶ X.obj (op (zeroIndex 1)))
    {l t q r : Δ[1] ⟶ X.obj (op (zeroIndex 1))}
    (hl : lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)) (𝟙 Δ[1]) ≫ S = l)
    (ht : lift (𝟙 Δ[1]) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1)) ≫ S = t)
    (hq : lift (𝟙 Δ[1]) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)) ≫ S = q)
    (hr : lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1)) (𝟙 Δ[1]) ≫ S = r)
    (hl₀ : intervalVertex 0 ≫ l = SSet.const a) (hl₁ : intervalVertex 1 ≫ l = SSet.const c)
    (ht₀ : intervalVertex 0 ≫ t = SSet.const c) (ht₁ : intervalVertex 1 ≫ t = SSet.const d)
    (hq₀ : intervalVertex 0 ≫ q = SSet.const a) (hq₁ : intervalVertex 1 ≫ q = SSet.const b)
    (hr₀ : intervalVertex 0 ≫ r = SSet.const b) (hr₁ : intervalVertex 1 ≫ r = SSet.const d) :
    pathHom q hq₀ hq₁ ≫ pathHom r hr₀ hr₁ = pathHom l hl₀ hl₁ ≫ pathHom t ht₀ ht₁ := by
  have hd₀ : intervalVertex 0 ≫ lift (𝟙 Δ[1]) (𝟙 Δ[1]) ≫ S = SSet.const a := by
    rw [← hl₀, ← hl, ← Category.assoc, ← Category.assoc]
    refine congrArg (· ≫ S) ?_
    simp [comp_lift, SSet.comp_const, intervalVertex]
  have hd₁ : intervalVertex 1 ≫ lift (𝟙 Δ[1]) (𝟙 Δ[1]) ≫ S = SSet.const d := by
    rw [← ht₁, ← ht, ← Category.assoc, ← Category.assoc]
    refine congrArg (· ≫ S) ?_
    simp [comp_lift, SSet.comp_const, intervalVertex]
  have hd : (lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1))
      (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1)) : Δ[1] ⟶ _) ≫ S = SSet.const d := by
    have := congrArg (SSet.stdSimplex.isTerminalObj₀.from Δ[1] ≫ ·) hd₁
    simpa only [← Category.assoc, intervalVertex, SSet.comp_const, comp_lift, Category.comp_id]
      using this
  refine Eq.trans (pathHom_comp_pathHom_of_constant_side (lift intervalMax (fst _ _) ≫ S)
    ?_ ?_ ?_ ?_ hq₀ hq₁ hr₀ hr₁ hd₀ hd₁) (pathHom_comp_pathHom_of_constant_side
      (lift (fst _ _) intervalMax ≫ S) ?_ ?_ ?_ ?_ hl₀ hl₁ ht₀ ht₁ hd₀ hd₁).symm
  · rw [← Category.assoc, comp_lift, pathSpace.incl, lift_const_zero_id_intervalMax, lift_fst, hq]
  · rw [← Category.assoc, comp_lift, lift_id_const_one_intervalMax, lift_fst, hr]
  · rw [← Category.assoc, comp_lift, lift_id_const_zero_intervalMax, lift_fst]
  · rw [← Category.assoc, comp_lift, pathSpace.incl, lift_const_one_id_intervalMax, lift_fst, hd]
  · rw [← Category.assoc, comp_lift, pathSpace.incl, lift_const_zero_id_intervalMax, lift_fst, hl]
  · rw [← Category.assoc, comp_lift, lift_id_const_one_intervalMax, lift_fst, ht]
  · rw [← Category.assoc, comp_lift, lift_id_const_zero_intervalMax, lift_fst]
  · rw [← Category.assoc, comp_lift, pathSpace.incl, lift_const_one_id_intervalMax, lift_fst, hd]

/-- The map from the square to the triangle with the sides `0 → 1` and `1 → 2` of the triangle as
the first and the last side. -/
def squareToTriangle : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ Δ[2] where
  app _ := ↾fun x => SSet.stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk
    ((⟨fun x => if x.1 = 1 then 2 else x.2.castSucc, by decide⟩ : Fin 2 × Fin 2 →o Fin 3).comp
      ((SSet.stdSimplex.objEquiv x.1).toOrderHom.prod (SSet.stdSimplex.objEquiv x.2).toOrderHom)))
  naturality _ _ _ := rfl

/-- **A triangle of objects composes the morphisms of its sides.** -/
theorem pathHom_comp_pathHom_of_triangle (T : Δ[2] ⟶ X.obj (op (zeroIndex 1)))
    {K₁ K₂ K : Δ[1] ⟶ X.obj (op (zeroIndex 1))} (h₂ : SSet.stdSimplex.δ 2 ≫ T = K₁)
    (h₀ : SSet.stdSimplex.δ 0 ≫ T = K₂) (h₁ : SSet.stdSimplex.δ 1 ≫ T = K)
    (a₁ : intervalVertex 0 ≫ K₁ = SSet.const a) (b₁ : intervalVertex 1 ≫ K₁ = SSet.const b)
    (b₂ : intervalVertex 0 ≫ K₂ = SSet.const b) (c₂ : intervalVertex 1 ≫ K₂ = SSet.const c)
    (a₃ : intervalVertex 0 ≫ K = SSet.const a) (c₃ : intervalVertex 1 ≫ K = SSet.const c) :
    pathHom K₁ a₁ b₁ ≫ pathHom K₂ b₂ c₂ = pathHom K a₃ c₃ := by
  refine pathHom_comp_pathHom_of_constant_side (squareToTriangle ≫ T) ?_ ?_ ?_ ?_ a₁ b₁ b₂ c₂ a₃ c₃
  · rw [← h₂, ← Category.assoc]
    refine congrArg (· ≫ T) (SSet.yonedaEquiv.injective (SSet.stdSimplex.objEquiv.injective ?_))
    ext i : 3
    fin_cases i <;> rfl
  · rw [← h₀, ← Category.assoc]
    refine congrArg (· ≫ T) (SSet.yonedaEquiv.injective (SSet.stdSimplex.objEquiv.injective ?_))
    ext i : 3
    fin_cases i <;> rfl
  · rw [← h₁, ← Category.assoc]
    refine congrArg (· ≫ T) (SSet.yonedaEquiv.injective (SSet.stdSimplex.objEquiv.injective ?_))
    ext i : 3
    fin_cases i <;> rfl
  · rw [← Category.assoc, show pathSpace.incl _ 1 ≫ squareToTriangle =
        SSet.stdSimplex.isTerminalObj₀.from _ ≫ intervalVertex 1 ≫ SSet.stdSimplex.δ 0 from ?_,
      Category.assoc, Category.assoc, h₀, c₂, SSet.comp_const]
    refine SSet.yonedaEquiv.injective (SSet.stdSimplex.objEquiv.injective ?_)
    ext i : 3
    fin_cases i <;> rfl

end Squares

/-- **Maps of simplicial spaces send the morphism of a path to that of the image path.** -/
theorem map_pathHom (f : X ⟶ Y) (γ : Δ[1] ⟶ X.obj (op (zeroIndex 1)))
    (h₀ : intervalVertex 0 ≫ γ = SSet.const a) (h₁ : intervalVertex 1 ≫ γ = SSet.const b)
    (g₀ : intervalVertex 0 ≫ γ ≫ f.app (op (zeroIndex 1)) = SSet.const (objMap f a))
    (g₁ : intervalVertex 1 ≫ γ ≫ f.app (op (zeroIndex 1)) = SSet.const (objMap f b)) :
    (hoCat.map f).map (pathHom γ h₀ h₁) = pathHom (γ ≫ f.app (op (zeroIndex 1))) g₀ g₁ := by
  let φ : X.zeroSlice ⟶ Y.zeroSlice :=
    Functor.whiskerRight (curryMap f) ((evaluation _ _).obj (op (zeroIndex 0)))
  have e (z : X.Obj) : (φ.app (op ⦋0⦌)).app (op ⦋0⦌) (X.objZero z) = Y.objZero (objMap f z) :=
    ConcreteCategory.congr_hom (NatTrans.congr_app
      (f.naturality (toZero ((consFunctor 0).obj (⦋0⦌, zeroIndex 0))).op) (op ⦋0⦌)) z
  refine (hoCat.map_map_homMk f _).trans (congrArg (hoCat.homMk (x := objMap f a)
    (y := objMap f b)) ?_)
  refine (SSet.yonedaEquiv_comp _ _).symm.trans (congrArg SSet.yonedaEquiv ?_)
  dsimp only [homSpaceMap, hoPullbackFunctor.map, mapSpace.pathPoint]
  erw [hoPullback.mk_map]
  refine hoPullback.mk_congr _ _ ?_ (Category.comp_id _) ?_
  · refine (SSet.const_comp _ _).trans (congrArg SSet.const ?_)
    refine Eq.trans ?_ (congrArg ((Y.zeroSlice.σ 0).app (op ⦋0⦌)) (e a))
    exact congrArg (fun t => t.app (op ⦋0⦌) (X.objZero a))
      (φ.naturality (SimplexCategory.σ (0 : Fin 1)).op)
  · refine (pathSpace.ofHom_map _ _).trans (congrArg pathSpace.ofHom ((lift_map _ _ _ _).trans ?_))
    exact congrArg₂ lift ((SSet.const_comp _ _).trans (congrArg SSet.const (e a)))
      ((Category.assoc _ _ _).trans ((congrArg (γ ≫ ·) (f.naturality _)).trans
        (Category.assoc _ _ _).symm))

end AdditionalLemmas.CircleCore

end
