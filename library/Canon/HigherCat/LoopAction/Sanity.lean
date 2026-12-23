import Canon.HigherCat.LoopAction
import Canon.HigherCat.HoCat.Sanity
import Canon.HigherCat.HoCat.Witnesses.IsoEquivalent
import Canon.Lemmas.HigherCat.ClosedCellsConst
import Canon.Lemmas.HigherCat.ClosedCellsValue
import Canon.Lemmas.HigherCat.GroupNerveArrows
import Canon.Lemmas.HigherCat.LoopActionUnit
import Canon.Lemmas.HigherCat.LoopingPath
import Canon.Lemmas.HigherCat.ToConstGamma
import Canon.PrTensor.FramedFieldTheory.Witnesses.DiscreteValues
import Canon.PrTensor.FramedFieldTheory.Witnesses.LoopValueComplete

/-!
# Tests of the monodromy of loops of closed cells

* The morphism of a path: the constant path gives the identity, the three sides of a triangle
  of objects give a composite, every such morphism is an isomorphism, and maps commute with it.
* Paths only: without non-constant paths every loop gives the identity.
* Intertwining: every index needs a loop; the endomorphisms are determined up to one
  conjugation; the relation is preserved by maps of the common target.
* The classifying space of a group: the monodromy of the loop of an element is the element,
  and a family of endomorphisms intertwines the loops of a family of elements exactly when one
  element conjugates the second family to the first. So the trivial action, the inverse action
  and conjugation by a separate element for each index fail.
* Values of field theories: a value needs a closed cell and loops; for the identity theory of
  the classifying space of a group the values are the conjugates of the monodromy, also after
  passing to the resolution in which values are compared.
-/

namespace HigherCat.LoopActionSanity

universe v u w

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
  NUpleSimplicialSpace HoCatSanity

variable {n : ℕ} {X Y R : NUpleSimplicialSpace.{u} (n + 1)}

/-! ### The morphism of a path -/

/-- The constant path gives the identity. -/
theorem homOfPath_const (x : X.Obj)
    (h₀ : intervalVertex 0 ≫ (SSet.const (X.objZero x) : Δ[1] ⟶ X.zeroSlice _⦋0⦌) =
      SSet.const (X.objZero x))
    (h₁ : intervalVertex 1 ≫ (SSet.const (X.objZero x) : Δ[1] ⟶ X.zeroSlice _⦋0⦌) =
      SSet.const (X.objZero x)) :
    hoCat.homOfPath (x := x) (y := x) (SSet.const (X.objZero x)) h₀ h₁ =
      𝟙 (hoCat.mk x) := by
  refine Eq.trans ?_ (hoCat.homMk_idHom x)
  refine congrArg hoCat.homMk ?_
  exact (mapSpace.yonedaEquiv_pathPoint_const X.zeroSlice _ (mapSpace.edgeSource_σ _ _)
    (mapSpace.edgeTarget_σ _ _)).trans
    ((mapSpace.idPoint_eq_point _ _).symm.trans (X.idHom_eq_idPoint x).symm)

/-- In a simplicial space, for a triangle `τ` of objects with sides `q`, `r` and `s`, the
degenerate arrow at the first vertex with the paths `q` and `s` is joined by an edge to the
degenerate arrow at the second vertex with the constant path and the path `r`. -/
theorem nonempty_edge_slide (S : SimplicialObject SSet.{u}) {x y z : (S _⦋0⦌) _⦋0⦌}
    (τ : Δ[2] ⟶ S _⦋0⦌) (q r s : Δ[1] ⟶ S _⦋0⦌) (hq : SSet.stdSimplex.δ 2 ≫ τ = q)
    (hr : SSet.stdSimplex.δ 0 ≫ τ = r) (hs : SSet.stdSimplex.δ 1 ≫ τ = s)
    (hq₀ : intervalVertex 0 ≫ q = SSet.const x) (hq₁ : intervalVertex 1 ≫ q = SSet.const y)
    (hr₀ : intervalVertex 0 ≫ r = SSet.const y) (hr₁ : intervalVertex 1 ≫ r = SSet.const z)
    (hs₀ : intervalVertex 0 ≫ s = SSet.const x) (hs₁ : intervalVertex 1 ≫ s = SSet.const z) :
    Nonempty (SSet.Edge
      (SSet.yonedaEquiv (mapSpace.pathPoint S ((S.σ 0).app (op ⦋0⦌) x) q s
        (by rw [hq₀, mapSpace.edgeSource_σ]) hq₁ (by rw [hs₀, mapSpace.edgeTarget_σ]) hs₁))
      (SSet.yonedaEquiv (mapSpace.pathPoint S ((S.σ 0).app (op ⦋0⦌) y) (SSet.const y) r
        (by rw [SSet.comp_const, mapSpace.edgeSource_σ]) (SSet.comp_const _ _)
        (by rw [hr₀, mapSpace.edgeTarget_σ]) hr₁))) := by
  have w₀ : (q ≫ S.σ 0) ≫ lift (S.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
      (S.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op) =
      MonoidalClosed.curry (lift (intervalMax ≫ q) (squareToTriangle ≫ τ)) ≫
        pathSpace.ev _ 0 := by
    rw [pathSpace.comp_ev, MonoidalClosed.uncurry_curry, pathSpace.incl, Category.assoc,
      comp_lift, σ_comp_map_const, σ_comp_map_const, comp_lift, Category.comp_id,
      comp_lift, reassoc_of% lift_const_zero_id_intervalMax,
      reassoc_of% lift_const_zero_id_squareToTriangle, hq]
  have hz : (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 2) : Δ[0] ⟶ Δ[2]) ≫ τ =
      SSet.const z := by
    rw [← hr₁, ← hr, ← Category.assoc]
    congr 1
  have w₁ : SSet.stdSimplex.isTerminalObj₀.from Δ[1] ≫
      (lift (SSet.const y) (SSet.const z) : Δ[0] ⟶ S _⦋0⦌ ⊗ S _⦋0⦌) =
      MonoidalClosed.curry (lift (intervalMax ≫ q) (squareToTriangle ≫ τ)) ≫
        pathSpace.ev _ 1 := by
    rw [pathSpace.comp_ev, MonoidalClosed.uncurry_curry, pathSpace.incl, comp_lift,
      comp_lift, reassoc_of% lift_const_one_id_intervalMax,
      reassoc_of% lift_const_one_id_squareToTriangle,
      ← SSet.comp_const (SSet.stdSimplex.isTerminalObj₀.from Δ[1])
        (SSet.stdSimplex.obj₀Equiv.symm 1),
      ← SSet.comp_const (SSet.stdSimplex.isTerminalObj₀.from Δ[1])
        (SSet.stdSimplex.obj₀Equiv.symm 2), Category.assoc, Category.assoc, hq₁, hz]
  refine ⟨edgeOfEndpoints (hoPullback.mk (q ≫ S.σ 0)
    (SSet.stdSimplex.isTerminalObj₀.from Δ[1])
    (MonoidalClosed.curry (lift (intervalMax ≫ q) (squareToTriangle ≫ τ))) w₀ w₁) ?_ ?_⟩
  · refine (hoPullback.comp_mk _ _ _ _ _ _).trans (hoPullback.mk_congr _ _ ?_ ?_ ?_)
    · rw [← Category.assoc, hq₀, SSet.const_comp]
    · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
    · rw [← MonoidalClosed.curry_natural_left, pathSpace.ofHom, whiskerLeft_intervalVertex,
        Category.assoc, comp_lift, reassoc_of% lift_id_const_zero_intervalMax,
        reassoc_of% lift_id_const_zero_squareToTriangle, hs]
  · refine (hoPullback.comp_mk _ _ _ _ _ _).trans (hoPullback.mk_congr _ _ ?_ ?_ ?_)
    · rw [← Category.assoc, hq₁, SSet.const_comp]
    · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
    · rw [← MonoidalClosed.curry_natural_left, pathSpace.ofHom, whiskerLeft_intervalVertex,
        Category.assoc, comp_lift, reassoc_of% lift_id_const_one_intervalMax,
        reassoc_of% lift_id_const_one_squareToTriangle, hr]
      exact congrArg (fun w => MonoidalClosed.curry (fst _ _ ≫ lift w r))
        ((congrArg (· ≫ q) ((SSet.comp_const (SSet.stdSimplex.isTerminalObj₀.from Δ[1])
          (SSet.stdSimplex.obj₀Equiv.symm 1)).symm)).trans ((Category.assoc _ _ _).trans
            ((congrArg _ hq₁).trans (SSet.comp_const _ _))))

/-- In a simplicial space, for paths `q` from `x` to `y` and `s` from `x` to `z`, the doubly
degenerate triangle at `x` with the constant path, `q` and `s` is a witness with first arrow
that of `q`, composite that of `s` and second arrow the degenerate one with both paths. -/
theorem exists_pathWitness (S : SimplicialObject SSet.{u}) {x y z : (S _⦋0⦌) _⦋0⦌}
    (q s : Δ[1] ⟶ S _⦋0⦌) (hq₀ : intervalVertex 0 ≫ q = SSet.const x)
    (hq₁ : intervalVertex 1 ≫ q = SSet.const y) (hs₀ : intervalVertex 0 ≫ s = SSet.const x)
    (hs₁ : intervalVertex 1 ≫ s = SSet.const z) :
    ∃ t : (compSpace S x y z) _⦋0⦌,
      (compSpace.first S x y z).app (op ⦋0⦌) t = SSet.yonedaEquiv (mapSpace.pathPoint S
        ((S.σ 0).app (op ⦋0⦌) x) (SSet.const x) q (by rw [SSet.comp_const, mapSpace.edgeSource_σ])
        (SSet.comp_const _ _) (by rw [hq₀, mapSpace.edgeTarget_σ]) hq₁) ∧
      (compSpace.second S x y z).app (op ⦋0⦌) t = SSet.yonedaEquiv (mapSpace.pathPoint S
        ((S.σ 0).app (op ⦋0⦌) x) q s (by rw [hq₀, mapSpace.edgeSource_σ]) hq₁
        (by rw [hs₀, mapSpace.edgeTarget_σ]) hs₁) ∧
      (compSpace.composite S x y z).app (op ⦋0⦌) t = SSet.yonedaEquiv (mapSpace.pathPoint S
        ((S.σ 0).app (op ⦋0⦌) x) (SSet.const x) s (by rw [SSet.comp_const, mapSpace.edgeSource_σ])
        (SSet.comp_const _ _) (by rw [hs₀, mapSpace.edgeTarget_σ]) hs₁) := by
  have hd : ∀ j : Fin 3, triangleVertex S
      ((S.σ 0).app (op ⦋0⦌) ((S.σ 0).app (op ⦋0⦌) x)) j = x := fun j => by
    have h : SimplexCategory.const ⦋0⦌ ⦋2⦌ j ≫ SimplexCategory.σ (0 : Fin 2) ≫
        SimplexCategory.σ (0 : Fin 1) = 𝟙 ⦋0⦌ := Subsingleton.elim _ _
    simp only [triangleVertex, SimplicialObject.σ, ← NatTrans.comp_app_apply, ← Functor.map_comp,
      ← op_comp, h, op_id, S.map_id]
    rfl
  refine ⟨SSet.yonedaEquiv (compSpace.pathPoint S
    ((S.σ 0).app (op ⦋0⦌) ((S.σ 0).app (op ⦋0⦌) x)) (SSet.const x) q s
    (by rw [SSet.comp_const, hd]) (SSet.comp_const _ _) (by rw [hq₀, hd]) hq₁
    (by rw [hs₀, hd]) hs₁), ?_, ?_, ?_⟩
  · exact (SSet.yonedaEquiv_comp _ _).symm.trans (congrArg SSet.yonedaEquiv
      ((compSpace.pathPoint_first S _ _ _ _ _ _ _ _ _ _).trans
        (mapSpace.pathPoint_congr S (δ_σ_σ x 2) _ _ _ _ _ _ _ _)))
  · exact (SSet.yonedaEquiv_comp _ _).symm.trans (congrArg SSet.yonedaEquiv
      ((compSpace.pathPoint_second S _ _ _ _ _ _ _ _ _ _).trans
        (mapSpace.pathPoint_congr S (δ_σ_σ x 0) _ _ _ _ _ _ _ _)))
  · exact (SSet.yonedaEquiv_comp _ _).symm.trans (congrArg SSet.yonedaEquiv
      ((compSpace.pathPoint_composite S _ _ _ _ _ _ _ _ _ _).trans
        (mapSpace.pathPoint_congr S (δ_σ_σ x 1) _ _ _ _ _ _ _ _)))

/-- The three sides of a triangle of objects: the morphism of the side from the first to the
second vertex followed by that of the side from the second to the third is that of the third
side. So monodromy takes composites of paths to composites, in their order. -/
theorem homOfPath_comp {x y z : X.Obj} (τ : Δ[2] ⟶ X.zeroSlice _⦋0⦌)
    (q r s : Δ[1] ⟶ X.zeroSlice _⦋0⦌) (hq : SSet.stdSimplex.δ 2 ≫ τ = q)
    (hr : SSet.stdSimplex.δ 0 ≫ τ = r) (hs : SSet.stdSimplex.δ 1 ≫ τ = s)
    (hq₀ : intervalVertex 0 ≫ q = SSet.const (X.objZero x))
    (hq₁ : intervalVertex 1 ≫ q = SSet.const (X.objZero y))
    (hr₀ : intervalVertex 0 ≫ r = SSet.const (X.objZero y))
    (hr₁ : intervalVertex 1 ≫ r = SSet.const (X.objZero z))
    (hs₀ : intervalVertex 0 ≫ s = SSet.const (X.objZero x))
    (hs₁ : intervalVertex 1 ≫ s = SSet.const (X.objZero z)) :
    hoCat.homOfPath q hq₀ hq₁ ≫ hoCat.homOfPath r hr₀ hr₁ = hoCat.homOfPath s hs₀ hs₁ := by
  obtain ⟨t, h₁, h₂, h₃⟩ := exists_pathWitness X.zeroSlice q s hq₀ hq₁ hs₀ hs₁
  obtain ⟨e⟩ := nonempty_edge_slide X.zeroSlice τ q r s hq hr hs hq₀ hq₁ hr₀ hr₁ hs₀ hs₁
  have k := hoCat.homMk_comp (X := X) (x := x) (y := y) (z := z) t
  have c₁ : objMap (X.compFirst x y z) t = _ := h₁
  have c₂ : objMap (X.compSecond x y z) t = _ := h₂
  have c₃ : objMap (X.compComposite x y z) t = _ := h₃
  rw [c₁, c₂, c₃, hoCat.homMk_eq_of_isEquivalentObj (isEquivalentObj_of_edge _ e)] at k
  exact k

/-- A map of simplicial spaces, read on homotopy fibres over any names of the images of the
two base points, carries the point of an arrow with paths to that of the image arrow with the
image paths. -/
theorem pathPoint_comp_map {S S' : SimplicialObject SSet.{u}} (φ : S ⟶ S')
    {x y : (S _⦋0⦌) _⦋0⦌} {x' y' : (S' _⦋0⦌) _⦋0⦌}
    (hx : (φ.app (op ⦋0⦌)).app (op ⦋0⦌) x = x') (hy : (φ.app (op ⦋0⦌)).app (op ⦋0⦌) y = y')
    (q : Δ[1] ⟶ S _⦋0⦌) (h₀ : intervalVertex 0 ≫ q = SSet.const x)
    (h₁ : intervalVertex 1 ≫ q = SSet.const y) :
    ∃ (g₀ : intervalVertex 0 ≫ q ≫ φ.app (op ⦋0⦌) = SSet.const x')
      (g₁ : intervalVertex 1 ≫ q ≫ φ.app (op ⦋0⦌) = SSet.const y'),
      ∀ hf hg, mapSpace.pathPoint S ((S.σ 0).app (op ⦋0⦌) x) (SSet.const x) q
          (by rw [SSet.comp_const, mapSpace.edgeSource_σ]) (SSet.comp_const _ _)
          (by rw [h₀, mapSpace.edgeTarget_σ]) h₁ ≫
          hoPullback.map (f' := lift (S'.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
              (S'.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op))
            (g' := lift (SSet.const x') (SSet.const y'))
            (φ.app (op ⦋1⦌)) (𝟙 Δ[0]) (φ.app (op ⦋0⦌) ⊗ₘ φ.app (op ⦋0⦌)) hf hg =
        mapSpace.pathPoint S' ((S'.σ 0).app (op ⦋0⦌) x') (SSet.const x') (q ≫ φ.app (op ⦋0⦌))
          (by rw [SSet.comp_const, mapSpace.edgeSource_σ]) (SSet.comp_const _ _)
          (by rw [g₀, mapSpace.edgeTarget_σ]) g₁ := by
  subst hx hy
  refine ⟨by rw [← Category.assoc, h₀, SSet.const_comp],
    by rw [← Category.assoc, h₁, SSet.const_comp], fun hf hg => ?_⟩
  refine (hoPullback.mk_map _ _ _ _ _ _ _ _ _ _).trans (hoPullback.mk_congr _ _ ?_ ?_ ?_)
  · rw [SSet.const_comp]
    exact congrArg SSet.const
      (congrArg (fun t => t.app (op ⦋0⦌) x) (φ.naturality (SimplexCategory.σ 0).op))
  · exact Category.comp_id _
  · rw [pathSpace.ofHom_map, lift_map, SSet.const_comp]

/-- Maps of multi-simplicial spaces carry the morphism of a path to that of its image. -/
theorem map_homOfPath (f : X ⟶ Y) {x y : X.Obj} (q : Δ[1] ⟶ X.zeroSlice _⦋0⦌)
    (h₀ : intervalVertex 0 ≫ q = SSet.const (X.objZero x))
    (h₁ : intervalVertex 1 ≫ q = SSet.const (X.objZero y)) :
    ∃ (g₀ : intervalVertex 0 ≫ q ≫ ((curryMap f).app (op ⦋0⦌)).app (op (zeroIndex n)) =
        SSet.const (Y.objZero (objMap f x)))
      (g₁ : intervalVertex 1 ≫ q ≫ ((curryMap f).app (op ⦋0⦌)).app (op (zeroIndex n)) =
        SSet.const (Y.objZero (objMap f y))),
      (hoCat.map f).map (hoCat.homOfPath q h₀ h₁) =
        hoCat.homOfPath (q ≫ ((curryMap f).app (op ⦋0⦌)).app (op (zeroIndex n))) g₀ g₁ := by
  let φ : X.zeroSlice ⟶ Y.zeroSlice :=
    Functor.whiskerRight (curryMap f) ((evaluation _ SSet.{u}).obj (op (zeroIndex n)))
  have hz : ∀ w : X.Obj, ((φ.app (op ⦋0⦌)).app (op ⦋0⦌)) (X.objZero w) =
      Y.objZero (objMap f w) := fun w =>
    congrArg (fun t => t.app (op ⦋0⦌) w)
      (f.naturality (toZero ((consFunctor n).obj (⦋0⦌, zeroIndex n))).op)
  obtain ⟨g₀, g₁, h⟩ := pathPoint_comp_map φ (hz x) (hz y) q h₀ h₁
  refine ⟨g₀, g₁, (hoCat.map_map_homMk f _).trans (congrArg hoCat.homMk ?_)⟩
  exact (SSet.yonedaEquiv_comp _ ((homSpaceMap f x y).app (op (zeroIndex n)))).symm.trans
    (congrArg SSet.yonedaEquiv (h (by ext : 1 <;> simp)
      (by rw [lift_map, SSet.const_comp, SSet.const_comp, hz, hz, Category.id_comp])))

/-- In a simplicial space, for a path `q` from `x` to `y`, the doubly degenerate triangle at
`x` with the paths `q`, constant and `q` is a witness from the arrow with `q` at its source and
the arrow with `q` at its target to an arrow joined to the identity arrow of `y`. -/
theorem exists_inverseWitness (S : SimplicialObject SSet.{u}) {x y : (S _⦋0⦌) _⦋0⦌}
    (q : Δ[1] ⟶ S _⦋0⦌) (h₀ : intervalVertex 0 ≫ q = SSet.const x)
    (h₁ : intervalVertex 1 ≫ q = SSet.const y) :
    ∃ t : (compSpace S y x y) _⦋0⦌,
      (compSpace.first S y x y).app (op ⦋0⦌) t = SSet.yonedaEquiv (mapSpace.pathPoint S
        ((S.σ 0).app (op ⦋0⦌) x) q (SSet.const x) (by rw [h₀, mapSpace.edgeSource_σ]) h₁
        (by rw [SSet.comp_const, mapSpace.edgeTarget_σ]) (SSet.comp_const _ _)) ∧
      (compSpace.second S y x y).app (op ⦋0⦌) t = SSet.yonedaEquiv (mapSpace.pathPoint S
        ((S.σ 0).app (op ⦋0⦌) x) (SSet.const x) q (by rw [SSet.comp_const, mapSpace.edgeSource_σ])
        (SSet.comp_const _ _) (by rw [h₀, mapSpace.edgeTarget_σ]) h₁) ∧
      Nonempty (SSet.Edge ((compSpace.composite S y x y).app (op ⦋0⦌) t)
        (mapSpace.idPoint S y)) := by
  have hd : ∀ j : Fin 3, triangleVertex S
      ((S.σ 0).app (op ⦋0⦌) ((S.σ 0).app (op ⦋0⦌) x)) j = x := fun j => by
    have h : SimplexCategory.const ⦋0⦌ ⦋2⦌ j ≫ SimplexCategory.σ (0 : Fin 2) ≫
        SimplexCategory.σ (0 : Fin 1) = 𝟙 ⦋0⦌ := Subsingleton.elim _ _
    simp only [triangleVertex, SimplicialObject.σ, ← NatTrans.comp_app_apply, ← Functor.map_comp,
      ← op_comp, h, op_id, S.map_id]
    rfl
  refine ⟨SSet.yonedaEquiv (compSpace.pathPoint S
    ((S.σ 0).app (op ⦋0⦌) ((S.σ 0).app (op ⦋0⦌) x)) q (SSet.const x) q
    (by rw [h₀, hd]) h₁ (by rw [SSet.comp_const, hd]) (SSet.comp_const _ _)
    (by rw [h₀, hd]) h₁), ?_, ?_, ?_⟩
  · exact (SSet.yonedaEquiv_comp _ _).symm.trans (congrArg SSet.yonedaEquiv
      ((compSpace.pathPoint_first S _ _ _ _ _ _ _ _ _ _).trans
        (mapSpace.pathPoint_congr S (δ_σ_σ x 2) _ _ _ _ _ _ _ _)))
  · exact (SSet.yonedaEquiv_comp _ _).symm.trans (congrArg SSet.yonedaEquiv
      ((compSpace.pathPoint_second S _ _ _ _ _ _ _ _ _ _).trans
        (mapSpace.pathPoint_congr S (δ_σ_σ x 0) _ _ _ _ _ _ _ _)))
  · have h : (compSpace.composite S y x y).app (op ⦋0⦌) (SSet.yonedaEquiv (compSpace.pathPoint S
        ((S.σ 0).app (op ⦋0⦌) ((S.σ 0).app (op ⦋0⦌) x)) q (SSet.const x) q
        (by rw [h₀, hd]) h₁ (by rw [SSet.comp_const, hd]) (SSet.comp_const _ _)
        (by rw [h₀, hd]) h₁)) = SSet.yonedaEquiv (mapSpace.pathPoint S
          ((S.σ 0).app (op ⦋0⦌) x) q q (by rw [h₀, mapSpace.edgeSource_σ]) h₁
          (by rw [h₀, mapSpace.edgeTarget_σ]) h₁) :=
      (SSet.yonedaEquiv_comp _ _).symm.trans (congrArg SSet.yonedaEquiv
        ((compSpace.pathPoint_composite S _ _ _ _ _ _ _ _ _ _).trans
          (mapSpace.pathPoint_congr S (δ_σ_σ x 1) _ _ _ _ _ _ _ _)))
    rw [h]
    exact ⟨edgeOfEndpoints (mapSpace.pathEdge S q h₁)
      (mapSpace.vertex_zero_comp_pathEdge S q h₀ h₁)
      (mapSpace.vertex_one_comp_pathEdge S q h₁)⟩

/-- The morphism of a path is an isomorphism: the degenerate arrow with the path at its
source is inverse to it. -/
theorem isIso_homOfPath {x y : X.Obj} (q : Δ[1] ⟶ X.zeroSlice _⦋0⦌)
    (h₀ : intervalVertex 0 ≫ q = SSet.const (X.objZero x))
    (h₁ : intervalVertex 1 ≫ q = SSet.const (X.objZero y)) :
    IsIso (hoCat.homOfPath q h₀ h₁) := by
  obtain ⟨t, e₁, e₂, e₃⟩ := exists_pathWitness X.zeroSlice q (SSet.const (X.objZero x)) h₀ h₁
    (SSet.comp_const _ _) (SSet.comp_const _ _)
  obtain ⟨t', e₁', e₂', ⟨e₃'⟩⟩ := exists_inverseWitness X.zeroSlice q h₀ h₁
  have k := hoCat.homMk_comp (X := X) (x := x) (y := y) (z := x) t
  have k' := hoCat.homMk_comp (X := X) (x := y) (y := x) (z := y) t'
  have c₁ : objMap (X.compFirst x y x) t = _ := e₁
  have c₂ : objMap (X.compSecond x y x) t = _ := e₂
  have c₃ : objMap (X.compComposite x y x) t = _ := e₃
  have c₁' : objMap (X.compFirst y x y) t' = _ := e₁'
  have c₂' : objMap (X.compSecond y x y) t' = _ := e₂'
  have c₃' := hoCat.homMk_eq_of_isEquivalentObj (X := X) (x := y) (y := y)
    (a := objMap (X.compComposite y x y) t') (b := mapSpace.idPoint X.zeroSlice (X.objZero y))
    (isEquivalentObj_of_edge _ e₃')
  rw [c₁, c₂, c₃] at k
  rw [c₁', c₂', c₃', ← X.idHom_eq_idPoint y, hoCat.homMk_idHom] at k'
  exact ⟨_, k.trans (homOfPath_const x (SSet.comp_const _ _) (SSet.comp_const _ _)), k'⟩

/-- When objects have no paths but the constant ones, as in the nerve of a category with
discrete levels, a loop gives the identity: only paths of objects count. -/
theorem homOfPath_eq_id_of_hasConstantPaths (hX : HasConstantPaths (X.zeroSlice _⦋0⦌))
    {x : X.Obj} (q : Δ[1] ⟶ X.zeroSlice _⦋0⦌)
    (h₀ : intervalVertex 0 ≫ q = SSet.const (X.objZero x))
    (h₁ : intervalVertex 1 ≫ q = SSet.const (X.objZero x)) :
    hoCat.homOfPath q h₀ h₁ = 𝟙 (hoCat.mk x) := by
  have e : q = SSet.const (X.objZero x) := by
    have h := congrArg (lift (𝟙 (Δ[1] : SSet.{u})) (SSet.stdSimplex.isTerminalObj₀.from _) ≫ ·)
      (hX Δ[0] (fst Δ[1] Δ[0] ≫ q))
    rw [lift_fst_assoc, Category.id_comp, lift_snd_assoc, lift_fst_assoc, h₀, SSet.comp_const]
      at h
    exact h
  subst e
  exact homOfPath_const x h₀ h₁

/-- In the nerve of a category with discrete levels every loop gives the identity, so an
automorphism other than the identity does not come from a path. -/
theorem homOfPath_nerve_eq_id (C : Type u) [Category.{u} C]
    {x : (discreteSpace.obj (nerve C)).Obj}
    (q : Δ[1] ⟶ (discreteSpace.obj (nerve C)).zeroSlice _⦋0⦌)
    (h₀ : intervalVertex 0 ≫ q = SSet.const ((discreteSpace.obj (nerve C)).objZero x))
    (h₁ : intervalVertex 1 ≫ q = SSet.const ((discreteSpace.obj (nerve C)).objZero x)) :
    hoCat.homOfPath q h₀ h₁ = 𝟙 (hoCat.mk x) :=
  homOfPath_eq_id_of_hasConstantPaths (X := discreteSpace.obj (nerve C))
    (hasConstantPaths_discrete ((nerve C) _⦋0⦌)) q h₀ h₁

/-! ### Intertwining -/

variable {f : X ⟶ R} {u : Y ⟶ R} {x : X.Obj} {y : Y.Obj} {G : Type v}
  {loop : G → (Δ[1] ⟶ X.zeroSlice _⦋0⦌) → Prop} {act : G → (Y.homSpace y y).Obj}

/-- Two endomorphisms conjugate to the same one by `θ` and `θ'` are conjugate to each other. -/
theorem conj_unique {C : Type*} [Category C] {a b : C} (θ θ' : a ≅ b) {φ : a ⟶ a} {ψ ψ' : b ⟶ b}
    (h : φ ≫ θ.hom = θ.hom ≫ ψ) (h' : φ ≫ θ'.hom = θ'.hom ≫ ψ') :
    ψ ≫ (θ.symm ≪≫ θ').hom = (θ.symm ≪≫ θ').hom ≫ ψ' := by
  have e : θ.inv ≫ φ ≫ θ.hom = ψ := by rw [h, Iso.inv_hom_id_assoc]
  simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc, ← e, ← h']
  simp

/-- A fully faithful functor reflects conjugation. -/
theorem conj_preimage {C D : Type*} [Category C] [Category D] (F : C ⥤ D) [F.Full] [F.Faithful]
    {a b : C} (θ : F.obj a ≅ F.obj b) {φ : a ⟶ a} {ψ : b ⟶ b}
    (h : F.map φ ≫ θ.hom = θ.hom ≫ F.map ψ) :
    φ ≫ (F.preimageIso θ).hom = (F.preimageIso θ).hom ≫ ψ := by
  apply F.map_injective
  simpa using h

/-- The functor of a composite map on the class of an arrow. -/
theorem map_comp_homMk {R' : NUpleSimplicialSpace.{u} (n + 1)} (f : X ⟶ R) (r : R ⟶ R')
    {a b : X.Obj} (c : (X.homSpace a b).Obj) :
    (hoCat.map (f ≫ r)).map (hoCat.homMk c) =
      (hoCat.map r).map ((hoCat.map f).map (hoCat.homMk c)) := by
  refine (hoCat.map_map_homMk (f ≫ r) c).trans ?_
  refine Eq.trans ?_ ((congrArg (hoCat.map r).map (hoCat.map_map_homMk f c)).trans
    (hoCat.map_map_homMk r _)).symm
  exact congrArg (fun φ : X.homSpace a b ⟶ R'.homSpace _ _ => hoCat.homMk (objMap φ c))
    (homSpaceMap_comp f r a b)

/-- The functor of the identity map on the class of an arrow. -/
theorem map_id_homMk {a b : X.Obj} (c : (X.homSpace a b).Obj) :
    (hoCat.map (𝟙 X)).map (hoCat.homMk c) = hoCat.homMk c :=
  (hoCat.map_map_homMk (𝟙 X) c).trans
    (congrArg (fun φ : X.homSpace a b ⟶ X.homSpace a b => hoCat.homMk (objMap φ c))
      (homSpaceMap_id X a b))

/-- Nothing is asked of an index beyond its loops: when no index has a loop the relation says
just that the two images are isomorphic, whatever the endomorphisms are. -/
theorem conjugatesLoops_iff_of_no_loop (h : ∀ g q, ¬ loop g q) :
    hoCat.ConjugatesLoops f u x y loop act ↔
      Nonempty (hoCat.mk (objMap f x) ≅ hoCat.mk (objMap u y)) :=
  ⟨fun ⟨θ, _⟩ => ⟨θ⟩, fun ⟨θ⟩ => ⟨θ, fun g q _ _ hg => absurd hg (h g q)⟩⟩

/-- With no indices the relation says that the two images are isomorphic: it does not decide
the value by itself, and so holds for empty families whenever the value is right. -/
theorem conjugatesLoops_of_isEmpty [IsEmpty G]
    (θ : hoCat.mk (objMap f x) ≅ hoCat.mk (objMap u y)) :
    hoCat.ConjugatesLoops f u x y loop act :=
  ⟨θ, isEmptyElim⟩

/-- The relation always makes the two images isomorphic, with no indices too. -/
theorem nonempty_iso_of_conjugatesLoops
    (h : hoCat.ConjugatesLoops f u x y loop act) :
    Nonempty (hoCat.mk (objMap f x) ≅ hoCat.mk (objMap u y)) :=
  ⟨h.choose⟩

/-- When every index has a loop at the object, two families of endomorphisms that intertwine the
same loops differ, in the common target, by one conjugation. -/
theorem conjugatesLoops_unique {act' : G → (Y.homSpace y y).Obj}
    (hq : ∀ g, ∃ q : Δ[1] ⟶ X.zeroSlice _⦋0⦌, intervalVertex 0 ≫ q = SSet.const (X.objZero x) ∧
      intervalVertex 1 ≫ q = SSet.const (X.objZero x) ∧ loop g q)
    (h : hoCat.ConjugatesLoops f u x y loop act)
    (h' : hoCat.ConjugatesLoops f u x y loop act') :
    ∃ α : hoCat.mk (objMap u y) ≅ hoCat.mk (objMap u y), ∀ g,
      (hoCat.map u).map (hoCat.homMk (act g)) ≫ α.hom =
        α.hom ≫ (hoCat.map u).map (hoCat.homMk (act' g)) := by
  obtain ⟨θ, hθ⟩ := h
  obtain ⟨θ', hθ'⟩ := h'
  refine ⟨θ.symm ≪≫ θ', fun g => ?_⟩
  obtain ⟨q, q₀, q₁, hg⟩ := hq g
  exact conj_unique θ θ' (hθ g q q₀ q₁ hg) (hθ' g q q₀ q₁ hg)

/-- A map out of the common target preserves the relation. -/
theorem conjugatesLoops_comp {R' : NUpleSimplicialSpace.{u} (n + 1)}
    (h : hoCat.ConjugatesLoops f u x y loop act) (r : R ⟶ R') :
    hoCat.ConjugatesLoops (f ≫ r) (u ≫ r) x y loop act := by
  obtain ⟨θ, hθ⟩ := h
  refine ⟨(hoCat.map r).mapIso θ, fun g q q₀ q₁ hg => ?_⟩
  refine (congrArg (· ≫ _) (map_comp_homMk f r _)).trans ?_
  refine Eq.trans ?_ (congrArg (_ ≫ ·) (map_comp_homMk u r (act g)).symm)
  exact ((hoCat.map r).map_comp _ _).symm.trans
    ((congrArg (hoCat.map r).map (hθ g q q₀ q₁ hg)).trans ((hoCat.map r).map_comp _ _))

/-- A comparison map that is a composite can be moved onto the object and its
endomorphisms. -/
theorem conjugatesLoops_comp_comparison {Y' : NUpleSimplicialSpace.{u} (n + 1)}
    (v : Y ⟶ Y') (w : Y' ⟶ R) :
    hoCat.ConjugatesLoops f (v ≫ w) x y loop act ↔
      hoCat.ConjugatesLoops f w x (objMap v y) loop
        (fun g => objMap (homSpaceMap v y y) (act g)) := by
  have e : ∀ g, (hoCat.map (v ≫ w)).map (hoCat.homMk (act g)) =
      (hoCat.map w).map (hoCat.homMk (objMap (homSpaceMap v y y) (act g))) := fun g =>
    (map_comp_homMk v w (act g)).trans (congrArg (hoCat.map w).map (hoCat.map_map_homMk v (act g)))
  constructor <;> rintro ⟨θ, hθ⟩ <;> refine ⟨θ, fun g q q₀ q₁ hg => ?_⟩
  · exact (hθ g q q₀ q₁ hg).trans (congrArg (θ.hom ≫ ·) (e g))
  · exact (hθ g q q₀ q₁ hg).trans (congrArg (θ.hom ≫ ·) (e g)).symm

/-! ### The classifying space of a group -/

section Group

variable (H : Type w) [Group H]

/-- The constant simplicial space on the classifying space of a group. -/
abbrev classifying : NUpleSimplicialSpace.{w} 1 :=
  NUpleSimplicialSpace.const 1 (nerve (SingleObj H))

/-- Its object. -/
abbrev point : (classifying H).Obj :=
  ComposableArrows.mk₀ (SingleObj.star H)

variable {H}

/-- The loop of an element. -/
noncomputable abbrev loopOf (h : H) : Δ[1] ⟶ (classifying H).zeroSlice _⦋0⦌ :=
  SSet.yonedaEquiv.symm
    (ComposableArrows.mk₁ (X₀ := SingleObj.star H) (X₁ := SingleObj.star H) h)

/-- The monodromy of the loop of an element. -/
noncomputable abbrev monodromy (h : H) :
    hoCat.mk (point H) ⟶ hoCat.mk (point H) :=
  hoCat.homOfPath (x := point H) (y := point H) (loopOf h)
    (GroupNerve.hom_point_ext _ _) (GroupNerve.hom_point_ext _ _)

/-- The arrow of the loop of an element, with the constant path at its source. -/
noncomputable abbrev arrowOf (h : H) : ((classifying H).homSpace (point H) (point H)).Obj :=
  SSet.yonedaEquiv (mapSpace.pathPoint (classifying H).zeroSlice
    (((classifying H).zeroSlice.σ 0).app (op ⦋0⦌) ((classifying H).objZero (point H)))
    (SSet.const ((classifying H).objZero (point H))) (loopOf h)
    (GroupNerve.hom_point_ext _ _) (GroupNerve.hom_point_ext _ _)
    (GroupNerve.hom_point_ext _ _) (GroupNerve.hom_point_ext _ _))

/-- Monodromy composes as the elements multiply. -/
theorem monodromy_comp (a b : H) : monodromy a ≫ monodromy b = monodromy (b * a) := by
  refine homOfPath_comp (x := point H) (y := point H) (z := point H) (SSet.yonedaEquiv.symm
    (ComposableArrows.mk₂ (X₀ := SingleObj.star H) (X₁ := SingleObj.star H)
      (X₂ := SingleObj.star H) a b)) _ _ _ ?_ ?_ ?_ _ _ _ _ _ _
  · exact (SSet.stdSimplex.δ_comp_yonedaEquiv_symm _ _).trans (congrArg _ (nerve.δ₂_mk₂_eq _ _))
  · exact (SSet.stdSimplex.δ_comp_yonedaEquiv_symm _ _).trans (congrArg _ (nerve.δ₀_mk₂_eq _ _))
  · exact (SSet.stdSimplex.δ_comp_yonedaEquiv_symm _ _).trans (congrArg _ (nerve.δ₁_mk₂_eq _ _))

/-- The monodromy of the loop of the unit is the identity. -/
theorem monodromy_one : monodromy (1 : H) = 𝟙 (hoCat.mk (point H)) := by
  have e : (SSet.const ((classifying H).objZero (point H)) :
      Δ[1] ⟶ (classifying H).zeroSlice _⦋0⦌) = loopOf 1 :=
    (GroupNerve.hom_interval_eq _).trans (congrArg _ (congrArg _
      (GroupNerve.elt_app_of_factors (SSet.stdSimplex.isTerminalObj₀.from Δ[1])
        (SSet.const ((classifying H).objZero (point H))) intervalEdge)))
  have h := homOfPath_const (X := classifying H) (point H)
    (GroupNerve.hom_point_ext _ _) (GroupNerve.hom_point_ext _ _)
  simp only [e] at h
  exact h

/-- The constant simplicial space on the classifying space is a Segal space. -/
theorem isSegalSpace_classifying : IsSegalSpace (classifying H).zeroSlice := by
  have : SSet.KanComplex (nerve (SingleObj H)) := kanComplex_nerve_of_groupoid _
  exact @isSegalSpace_const _ this

/-- The monodromy at the point is the group, through the loops: every endomorphism of the
point is the monodromy of the loop of exactly one element. -/
theorem monodromy_bijective : Function.Bijective (monodromy (H := H)) := by
  refine ⟨fun a b h => ?_, fun φ => ?_⟩
  · have e := (hoCat.homMk_eq_iff_of_isSegalSpace (classifying H) isSegalSpace_classifying
      (arrowOf a) (arrowOf b)).1 h
    have e' := congrArg (GroupNerve.arrowClass (G := H) _) e
    exact (GroupNerve.arrowElt_loopPoint _ a).symm.trans
      (e'.trans (GroupNerve.arrowElt_loopPoint _ b))
  · obtain ⟨c, rfl⟩ := hoCat.exists_eq_homMk_of_isSegalSpace (classifying H)
      isSegalSpace_classifying φ
    exact ⟨_, hoCat.homMk_congr
      (arrowClass_eq_of_π₀_mk_eq _ (GroupNerve.π₀_mk_eq_mk_loopPoint _ c)).symm⟩

/-- In the classifying space of a group, the endomorphisms of the elements `b` intertwine the
loops of the elements `a` exactly when one element conjugates every `a i` to `b i`. -/
theorem conjugatesLoops_classifying_iff {ι : Type v} (a b : ι → H) :
    hoCat.ConjugatesLoops (𝟙 (classifying H)) (𝟙 (classifying H)) (point H) (point H)
      (fun i q => q = loopOf (a i)) (fun i => arrowOf (b i)) ↔
      ∃ c : H, ∀ i, b i = c * a i * c⁻¹ := by
  constructor
  · rintro ⟨θ, hθ⟩
    obtain ⟨c, hc⟩ := monodromy_bijective.2 (show hoCat.mk (point H) ⟶ hoCat.mk (point H)
      from θ.hom)
    refine ⟨c, fun i => ?_⟩
    have h : monodromy (a i) ≫ monodromy c = monodromy c ≫ monodromy (b i) := by
      have e := (congrArg (· ≫ θ.hom) (map_id_homMk
        (X := classifying H) (arrowOf (a i)))).symm.trans
        ((hθ i (loopOf (a i)) (GroupNerve.hom_point_ext _ _) (GroupNerve.hom_point_ext _ _)
          rfl).trans (congrArg (θ.hom ≫ ·) (map_id_homMk (X := classifying H) (arrowOf (b i)))))
      rw [hc]
      exact e
    rw [monodromy_comp, monodromy_comp] at h
    rw [monodromy_bijective.1 h, mul_inv_cancel_right]
  · rintro ⟨c, hc⟩
    have := isIso_homOfPath (X := classifying H) (x := point H) (y := point H) (loopOf c)
      (GroupNerve.hom_point_ext _ _) (GroupNerve.hom_point_ext _ _)
    refine ⟨@asIso _ _ _ _ (monodromy c) this, ?_⟩
    rintro i q q₀ q₁ rfl
    refine (congrArg (· ≫ monodromy c) (map_id_homMk (X := classifying H) (arrowOf (a i)))).trans
      (Eq.trans ?_ (congrArg (monodromy c ≫ ·)
        (map_id_homMk (X := classifying H) (arrowOf (b i)))).symm)
    change monodromy (a i) ≫ monodromy c = monodromy c ≫ monodromy (b i)
    rw [monodromy_comp, monodromy_comp, hc i, inv_mul_cancel_right]

/-- The monodromy action of the group on the point is the left regular naming of its
elements: each element acts by itself. -/
theorem conjugatesLoops_classifying_self :
    hoCat.ConjugatesLoops (𝟙 (classifying H)) (𝟙 (classifying H)) (point H) (point H)
      (fun h q => q = loopOf h) (fun h : H => arrowOf h) :=
  (conjugatesLoops_classifying_iff id id).2 ⟨1, by simp⟩

/-- The trivial action is not the monodromy of a non-trivial group. -/
theorem not_conjugatesLoops_trivial [Nontrivial H] :
    ¬ hoCat.ConjugatesLoops (𝟙 (classifying H)) (𝟙 (classifying H)) (point H) (point H)
      (fun h q => q = loopOf h) (fun _ : H => arrowOf 1) := fun h => by
  obtain ⟨g, hg⟩ := exists_ne (1 : H)
  obtain ⟨c, hc⟩ := (conjugatesLoops_classifying_iff id fun _ => 1).1 h
  exact hg (conj_eq_one_iff.1 (hc g).symm)

end Group

/-- Direction: in the group of order three a loop does not act by its inverse. -/
theorem not_conjugatesLoops_inv :
    ¬ hoCat.ConjugatesLoops (𝟙 (classifying (Multiplicative (ZMod 3))))
      (𝟙 (classifying (Multiplicative (ZMod 3)))) (point _) (point _)
      (fun h q => q = loopOf h) (fun h : Multiplicative (ZMod 3) => arrowOf h⁻¹) := fun h => by
  obtain ⟨c, hc⟩ := (conjugatesLoops_classifying_iff id fun h => h⁻¹).1 h
  have h1 := hc (Multiplicative.ofAdd 1)
  rw [id, mul_comm c, mul_inv_cancel_right] at h1
  exact absurd h1 (by decide)

/-- One conjugation serves all indices: in the permutations of three letters two different
transpositions are each conjugate to the first, but they do not both act by it. -/
theorem not_conjugatesLoops_separate :
    ¬ hoCat.ConjugatesLoops (𝟙 (classifying (Equiv.Perm (Fin 3))))
      (𝟙 (classifying (Equiv.Perm (Fin 3)))) (point _) (point _)
      (fun i : Bool => fun q => q = loopOf (if i then Equiv.swap (0 : Fin 3) 1
        else Equiv.swap 1 2)) (fun _ => arrowOf (Equiv.swap (0 : Fin 3) 1)) := fun h => by
  obtain ⟨c, hc⟩ := (conjugatesLoops_classifying_iff
    (fun i : Bool => if i then Equiv.swap (0 : Fin 3) 1 else Equiv.swap 1 2)
    fun _ => Equiv.swap (0 : Fin 3) 1).1 h
  have e := mul_left_cancel (mul_right_cancel ((hc true).symm.trans (hc false)))
  exact absurd e (by decide)

/-! ### Values of field theories -/

section Value

variable {k : ℕ} {F A : SegalGamma ⥤ NUpleSimplicialSpace.{u} (1 + k)}
  (Z : (symmMonoidalFun F A).Obj)
  (p : ((F.obj (1 : ℕ)).obj (op (loopIndex k (zeroIndex 1)))) _⦋0⦌) {e : (A.obj (0 : ℕ)).Obj}
  {ℓ : (iteratedLooping k (A.obj (1 : ℕ)) (gammaBase A e (1 : ℕ))).Obj} {I : Type v}
  {γ : I → (Δ[1] ⟶ (F.obj (1 : ℕ)).obj
    (op (loopIndex k ((consFunctor 0).obj (⦋0⦌, zeroIndex 0))))) → Prop}
  {a : I → ((iteratedLooping k (A.obj (1 : ℕ)) (gammaBase A e (1 : ℕ))).homSpace ℓ ℓ).Obj}

/-- Only closed cells have monodromy values. -/
theorem not_sendsLoopsTo_of_not_hasUnitFaces
    (hp : ¬ closedCells.HasUnitFaces k F (zeroIndex 1) p) :
    ¬ symmMonoidalFun.SendsLoopsTo k Z p e ℓ γ a := fun ⟨h, _⟩ => hp h

/-- A strict theory has the values that its natural transformation intertwines. -/
theorem sendsLoopsTo_ofNatTrans (α : F ⟶ A)
    (hp : closedCells.HasUnitFaces k F (zeroIndex 1) p)
    (h : hoCat.ConjugatesLoops (n := 0) (closedCellsMap k α) (𝟙 (closedCells k A))
      (closedCells.ofCell k F (zeroIndex 1) p hp) (objMap (closedCells.ofLoop k A e) ℓ)
      (fun i q => γ i (q ≫ closedCells.toCell k F _))
      (fun i => objMap (homSpaceMap (closedCells.ofLoop k A e) ℓ ℓ) (a i))) :
    symmMonoidalFun.SendsLoopsTo k (symmMonoidalFun.ofNatTrans α) p e ℓ γ a := by
  refine ⟨hp, (conjugatesLoops_comp_comparison _ _).2 ?_⟩
  have h' := conjugatesLoops_comp h (closedCellsMap k (symmMonoidalFun.resolutionUnit A))
  rw [Category.id_comp] at h'
  unfold symmMonoidalFun.closedCellsValue
  rw [symmMonoidalFun.closedCellsMap_strictify_ofNatTrans]
  exact h'

/-- With no indices the relation asks for nothing beyond the value: a loop that is the value at
the closed cell, in the sense of `HigherCat.symmMonoidalFun.IsLoopValue`, has it. -/
theorem sendsLoopsTo_of_isLoopValue [IsEmpty I]
    (h : symmMonoidalFun.IsLoopValue k Z p e ℓ) :
    symmMonoidalFun.SendsLoopsTo k Z p e ℓ γ a :=
  ⟨h.1, conjugatesLoops_of_isEmpty
    (hoCat.nonempty_iso_of_isEquivalentObj (X := closedCells k (symmMonoidalFun.resolution A))
      h.2).some⟩

/-- Whatever the indices, the loop is the value at the closed cell in the homotopy category of
the closed cells of the resolution. -/
theorem nonempty_iso_of_sendsLoopsTo (h : symmMonoidalFun.SendsLoopsTo k Z p e ℓ γ a) :
    ∃ hp : closedCells.HasUnitFaces k F (zeroIndex 1) p, Nonempty
      (hoCat.mk (objMap (symmMonoidalFun.closedCellsValue k Z)
          (closedCells.ofCell k F (zeroIndex 1) p hp)) ≅
        hoCat.mk (objMap (symmMonoidalFun.loopComparison k A e) ℓ)) :=
  ⟨h.1, nonempty_iso_of_conjugatesLoops h.2⟩

/-- Only the classes of the endomorphisms in the homotopy category matter. -/
theorem sendsLoopsTo_congr
    {a' : I → ((iteratedLooping k (A.obj (1 : ℕ)) (gammaBase A e (1 : ℕ))).homSpace ℓ ℓ).Obj}
    (ha : ∀ i, hoCat.homMk (a i) = hoCat.homMk (a' i))
    (h : symmMonoidalFun.SendsLoopsTo k Z p e ℓ γ a) :
    symmMonoidalFun.SendsLoopsTo k Z p e ℓ γ a' := by
  obtain ⟨hp, θ, hθ⟩ := h
  exact ⟨hp, θ, fun i q q₀ q₁ hi => (hθ i q q₀ q₁ hi).trans
    (congrArg (fun m => θ.hom ≫ (hoCat.map _).map m) (ha i))⟩

/-- The actions on one value are one action when every index has a loop: two of them differ, in
the closed cells of the resolution, by a conjugation that does not depend on the index. -/
theorem sendsLoopsTo_unique
    {a' : I → ((iteratedLooping k (A.obj (1 : ℕ)) (gammaBase A e (1 : ℕ))).homSpace ℓ ℓ).Obj}
    (hp : closedCells.HasUnitFaces k F (zeroIndex 1) p)
    (hq : ∀ i, ∃ q : Δ[1] ⟶ (closedCells k F).zeroSlice _⦋0⦌,
      intervalVertex 0 ≫ q = SSet.const
        ((closedCells k F).objZero (closedCells.ofCell k F (zeroIndex 1) p hp)) ∧
      intervalVertex 1 ≫ q = SSet.const
        ((closedCells k F).objZero (closedCells.ofCell k F (zeroIndex 1) p hp)) ∧
      γ i (q ≫ closedCells.toCell k F _))
    (h : symmMonoidalFun.SendsLoopsTo k Z p e ℓ γ a)
    (h' : symmMonoidalFun.SendsLoopsTo k Z p e ℓ γ a') :
    ∃ α : hoCat.mk (objMap (symmMonoidalFun.loopComparison k A e) ℓ) ≅
        hoCat.mk (objMap (symmMonoidalFun.loopComparison k A e) ℓ), ∀ i,
      (hoCat.map (symmMonoidalFun.loopComparison k A e)).map (hoCat.homMk (a i)) ≫ α.hom =
        α.hom ≫ (hoCat.map (symmMonoidalFun.loopComparison k A e)).map (hoCat.homMk (a' i)) :=
  conjugatesLoops_unique hq h.2 h'.2

/-- Indices can be pulled back: a family of loops indexed through a map has the endomorphisms
indexed through the same map. -/
theorem sendsLoopsTo_reindex {J : Type v} (φ : J → I)
    (h : symmMonoidalFun.SendsLoopsTo k Z p e ℓ γ a) :
    symmMonoidalFun.SendsLoopsTo k Z p e ℓ (fun j => γ (φ j)) (fun j => a (φ j)) := by
  obtain ⟨hp, θ, hθ⟩ := h
  exact ⟨hp, θ, fun j => hθ (φ j)⟩

/-- On the value of the functor constant at the unit, which exists in every dimension, every
loop at a closed cell acts by the identity. -/
theorem sendsLoopsTo_unitObj_idHom (e : (A.obj (0 : ℕ)).Obj)
    (hp : closedCells.HasUnitFaces k F (zeroIndex 1) p)
    {ℓ' : (iteratedLooping k (A.obj (1 : ℕ)) (gammaBase A e (1 : ℕ))).Obj}
    (hℓ : IsEquivalentObj _ (iteratedLooping.base k (A.obj (1 : ℕ)) (gammaBase A e (1 : ℕ))) ℓ') :
    symmMonoidalFun.SendsLoopsTo k (symmMonoidalFun.unitObj F A e) p e ℓ'
      (fun (_ : PUnit.{v + 1}) q => q = SSet.const
        ((closedCells.toCell k F _).app (op ⦋0⦌)
          ((closedCells k F).objZero (closedCells.ofCell k F (zeroIndex 1) p hp))))
      (fun _ => (iteratedLooping k (A.obj (1 : ℕ)) (gammaBase A e (1 : ℕ))).idHom ℓ') :=
  symmMonoidalFun.sendsLoopsTo_unitObj k e hp hℓ (fun _ => hoCat.homMk_idHom _)

/-- In a complete target the relation with no indices is the value: it holds exactly when the
loop is the value in the sense of `HigherCat.symmMonoidalFun.IsLoopValue`. -/
theorem sendsLoopsTo_iff_isLoopValue [IsEmpty I]
    (kA : ∀ (m : SegalGamma) M, SSet.KanComplex ((A.obj m).obj M))
    (cA : ∀ M, IsWeakEquivalence (toUnit ((A.obj (0 : ℕ)).obj M)))
    (hA : IsCompleteNFoldSegal (A.obj (1 : ℕ))) :
    symmMonoidalFun.SendsLoopsTo k Z p e ℓ γ a ↔ symmMonoidalFun.IsLoopValue k Z p e ℓ := by
  refine ⟨fun h => ?_, sendsLoopsTo_of_isLoopValue Z p⟩
  obtain ⟨hp, ⟨i⟩⟩ := nonempty_iso_of_sendsLoopsTo Z p h
  exact ⟨hp, isEquivalentObj_of_hoCat_iso
    (closedCells.isCompleteNFoldSegal_closedCells_resolution k A e kA cA hA) i⟩

end Value

/-- The commutative monoid `N` as a target with only identity morphisms. -/
noncomputable abbrev monoidGamma (N : Type u) [AddCommMonoid N] :
    SegalGamma ⥤ NUpleSimplicialSpace.{u} (1 + 0) :=
  (gammaConst (1 + 0)).obj (AddCommMonCat.of N)

/-- The element `x` of `N` as an object of it. -/
noncomputable abbrev elementObj {N : Type u} [AddCommMonoid N] (x : N) :
    ((monoidGamma N).obj (1 : ℕ)).Obj :=
  gammaConst.ofElement (1 + 0) (op (loopIndex 0 (zeroIndex 1))) x

/-- The theory of a homomorphism `φ` takes the object `x` to `φ x` and to no other object: the
value depends on the theory, on the cell and on the loop. -/
theorem sendsLoopsTo_monoid_iff {N N' : Type u} [AddCommMonoid N] [AddCommMonoid N']
    (φ : N →+ N') (x : N) (y : N') (e : ((monoidGamma N').obj (0 : ℕ)).Obj)
    (a : Empty → ((iteratedLooping 0 ((monoidGamma N').obj (1 : ℕ))
      (gammaBase (monoidGamma N') e (1 : ℕ))).homSpace (elementObj y) (elementObj y)).Obj) :
    symmMonoidalFun.SendsLoopsTo 0
        (symmMonoidalFun.ofNatTrans ((gammaConst (1 + 0)).map (AddCommMonCat.ofHom φ)))
        (elementObj x) e (elementObj y) (fun i : Empty => Empty.elim i) a ↔
      φ x = y := by
  let η := (symmMonoidalFun.resolutionUnit (monoidGamma N')).app (1 : ℕ)
  have hp : closedCells.HasUnitFaces 0 (monoidGamma N) (zeroIndex 1) (elementObj x) :=
    fun _ _ i hi _ => absurd hi (Nat.not_lt_zero _)
  have hR : IsCompleteNFoldSegal (closedCells 0 (symmMonoidalFun.resolution (monoidGamma N'))) :=
    (isCompleteNFoldSegal_iff_of_levelwise
      (X := NUpleSimplicialSpace.const 1 (discrete.obj (Fin 1 → N'))) η
      (fun _ => discrete_kanComplex _)
      (fun K => symmMonoidalFun.kanComplex_resolution_obj_obj _ (1 : ℕ) K)
      (fun K => symmMonoidalFun.isWeakEquivalence_resolutionUnit_app_app _ (1 : ℕ) K)).1
      (@isCompleteNFoldSegal_const_of_kanComplex 1 _ (discrete_kanComplex _))
  have hval : objMap (symmMonoidalFun.closedCellsValue 0
      (symmMonoidalFun.ofNatTrans ((gammaConst (1 + 0)).map (AddCommMonCat.ofHom φ))))
      (closedCells.ofCell 0 (monoidGamma N) (zeroIndex 1) (elementObj x) hp) =
        objMap η (elementObj (φ x)) := by
    unfold symmMonoidalFun.closedCellsValue
    rw [symmMonoidalFun.closedCellsMap_strictify_ofNatTrans]
    rfl
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨_, ⟨i⟩⟩ := nonempty_iso_of_sendsLoopsTo _ _ h
    have hq : IsEquivalentObj (closedCells 0 (symmMonoidalFun.resolution (monoidGamma N')))
        (objMap η (elementObj (φ x))) (objMap η (elementObj y)) := by
      exact Eq.subst (motive := fun c => IsEquivalentObj _ c _) hval
        (isEquivalentObj_of_hoCat_iso hR i)
    exact congrFun (eq_of_isEquivalentObj_of_levelwise (S := Fin 1 → N') η
      (fun K => symmMonoidalFun.kanComplex_resolution_obj_obj _ (1 : ℕ) K)
      (fun K => symmMonoidalFun.isWeakEquivalence_resolutionUnit_app_app _ (1 : ℕ) K) hq) 0
  · subst h
    refine sendsLoopsTo_of_isLoopValue _ _ ⟨hp, ?_⟩
    refine Eq.subst (motive := fun c => IsEquivalentObj _ c _) hval.symm ?_
    exact isEquivalentObj_self _ _

/-- A cell of dimension one that is a non-zero element of a monoid is not closed, so no field
theory on the constant `Γ`-object has a monodromy value at it, even for no indices. -/
theorem not_sendsLoopsTo_ofElement {M : Type u} [AddCommMonoid M] {m : M} (hm : m ≠ 0)
    {A : SegalGamma ⥤ NUpleSimplicialSpace.{u} (1 + 1)}
    (Z : (symmMonoidalFun ((gammaConst (1 + 1)).obj (AddCommMonCat.of M)) A).Obj)
    (e : (A.obj (0 : ℕ)).Obj)
    (ℓ : (iteratedLooping 1 (A.obj (1 : ℕ)) (gammaBase A e (1 : ℕ))).Obj)
    (a : Empty → ((iteratedLooping 1 (A.obj (1 : ℕ)) (gammaBase A e (1 : ℕ))).homSpace ℓ ℓ).Obj) :
    ¬ symmMonoidalFun.SendsLoopsTo 1 Z
      (gammaConst.ofElement (1 + 1) (op (loopIndex 1 (zeroIndex 1))) m) e ℓ
      (fun i => Empty.elim i) a := by
  refine not_sendsLoopsTo_of_not_hasUnitFaces Z _ fun h => hm ?_
  refine (gammaConst.haveSameFaces_ofElement_iff (n := 1) 0 (zeroIndex 1) m 0).1 ?_
  have h' := h
  unfold closedCells.HasUnitFaces at h'
  rwa [gammaConst.map_app_app_eq_zero] at h'

/-! ### The identity theory of a classifying space -/

section ClassifyingTheory

variable (H : Type u) [Group H]

/-- The constant `Γ`-object at the classifying space of a group. -/
abbrev classifyingGamma : SegalGamma ⥤ NUpleSimplicialSpace.{u} (1 + 0) :=
  (Functor.const SegalGamma).obj (classifying H)

/-- The map to the resolution in which the values of the identity theory are compared is an
equivalence of homotopy categories. -/
theorem isEquivalence_map_resolutionUnit :
    (hoCat.map ((symmMonoidalFun.resolutionUnit (classifyingGamma H)).app
      (1 : ℕ))).IsEquivalence := by
  let X := classifying H
  let R : NUpleSimplicialSpace.{u} 1 :=
    (symmMonoidalFun.resolution (classifyingGamma H)).obj (1 : ℕ)
  let η : X ⟶ R := (symmMonoidalFun.resolutionUnit (classifyingGamma H)).app (1 : ℕ)
  have kX : ∀ M, SSet.KanComplex (X.obj M) := fun _ => kanComplex_nerve_of_groupoid _
  have kR : ∀ M, SSet.KanComplex (R.obj M) := fun M =>
    symmMonoidalFun.kanComplex_resolution_obj_obj (classifyingGamma H) (1 : ℕ) M
  have hη : ∀ M, IsWeakEquivalence (η.app M) := fun M =>
    symmMonoidalFun.isWeakEquivalence_resolutionUnit_app_app (classifyingGamma H) (1 : ℕ) M
  have hR : IsSegalSpace R.zeroSlice :=
    isSegalSpace_of_isWeakEquivalence_map _ (fun _ => kR _) fun {m m'} θ => by
      refine IsWeakEquivalence.of_comp_left
        (hη (op ((consFunctor 0).obj (m', zeroIndex 0)))) ?_
      have e := η.naturality ((consFunctor 0).map ((θ, 𝟙 (zeroIndex 0)) :
        ((m, zeroIndex 0) : SimplexCategory × (Fin 0 → SimplexCategory)) ⟶ (m', zeroIndex 0))).op
      exact (e.symm.trans (Category.id_comp _)) ▸ hη (op ((consFunctor 0).obj (m, zeroIndex 0)))
  refine hoCat.map_isEquivalence_of_isDwyerKanEquivalence isSegalSpace_classifying hR η
    ⟨fun y => ?_, fun x x' => ?_⟩
  · obtain ⟨w, hw⟩ := (hη (op (zeroIndex 1))).bijective_mapπ₀.2 (SSet.π₀.mk y)
    obtain ⟨x, rfl⟩ := SSet.π₀.mk_surjective w
    rw [SSet.mapπ₀_mk] at hw
    have : SSet.KanComplex (R.obj (op (zeroIndex 1))) := kR _
    obtain ⟨e⟩ := nonempty_edge_of_π₀_mk_eq (R.obj (op (zeroIndex 1))) hw
    exact ⟨x, isEquivalentObj_of_edge R e⟩
  · exact isWeakEquivalence_homSpaceMapOfEq_app η rfl rfl kX kR hη (op (zeroIndex 0))

variable {H}

/-- The identity theory of the classifying space: the value at the point, with the loops of
the elements `a i`, has the endomorphisms of the elements `b i` exactly when one element
conjugates every `a i` to `b i`. -/
theorem sendsLoopsTo_classifying_iff {ι : Type v} (a b : ι → H) :
    symmMonoidalFun.SendsLoopsTo 0
        (symmMonoidalFun.ofNatTrans (𝟙 (classifyingGamma H))) (point H) (point H) (point H)
        (fun i q => q = loopOf (a i)) (fun i => arrowOf (b i)) ↔
      ∃ c : H, ∀ i, b i = c * a i * c⁻¹ := by
  let η : classifying H ⟶ (symmMonoidalFun.resolution (classifyingGamma H)).obj (1 : ℕ) :=
    (symmMonoidalFun.resolutionUnit (classifyingGamma H)).app (1 : ℕ)
  have : (hoCat.map η).IsEquivalence := isEquivalence_map_resolutionUnit H
  have hk : closedCells.HasUnitFaces 0 (classifyingGamma H) (zeroIndex 1) (point H) :=
    fun _ _ i hi _ => absurd hi (Nat.not_lt_zero _)
  have key : symmMonoidalFun.SendsLoopsTo 0
      (symmMonoidalFun.ofNatTrans (𝟙 (classifyingGamma H))) (point H) (point H) (point H)
      (fun i q => q = loopOf (a i)) (fun i => arrowOf (b i)) ↔
      hoCat.ConjugatesLoops η η (point H) (point H)
        (fun i q => q = loopOf (a i)) (fun i => arrowOf (b i)) := by
    have hl : (fun i (q : Δ[1] ⟶ (closedCells 0 (classifyingGamma H)).zeroSlice _⦋0⦌) =>
        q ≫ closedCells.toCell 0 (classifyingGamma H) ((consFunctor 0).obj (⦋0⦌, zeroIndex 0)) =
          loopOf (a i)) =
        fun i q => q = loopOf (a i) := by
      funext i q
      exact congrArg (fun w => w = loopOf (a i)) (Category.comp_id q)
    have ha : ∀ i, objMap (homSpaceMap (closedCells.ofLoop 0 (classifyingGamma H) (point H))
        (point H) (point H)) (arrowOf (b i)) = arrowOf (b i) := fun i =>
      congrArg (fun φ : (classifying H).homSpace (point H) (point H) ⟶ _ =>
        objMap φ (arrowOf (b i)))
        (homSpaceMap_id (classifying H) (point H) (point H))
    refine Iff.trans (b := hoCat.ConjugatesLoops η η (point H) (point H)
      (fun i q => q ≫
        closedCells.toCell 0 (classifyingGamma H) ((consFunctor 0).obj (⦋0⦌, zeroIndex 0)) =
          loopOf (a i))
      (fun i => objMap (homSpaceMap (closedCells.ofLoop 0 (classifyingGamma H) (point H))
        (point H) (point H)) (arrowOf (b i)))) ?_ ?_
    · unfold symmMonoidalFun.SendsLoopsTo symmMonoidalFun.closedCellsValue
        symmMonoidalFun.loopComparison
      rw [symmMonoidalFun.strictify_ofNatTrans, Category.id_comp]
      exact ⟨fun ⟨_, h⟩ => (conjugatesLoops_comp_comparison _ _).1 h,
        fun h => ⟨hk, (conjugatesLoops_comp_comparison _ _).2 h⟩⟩
    · exact iff_of_eq (congrArg₂ (hoCat.ConjugatesLoops η η (point H) (point H)) hl
        (funext ha))
  rw [key, ← conjugatesLoops_classifying_iff]
  refine ⟨?_, fun h => ?_⟩
  · rintro ⟨θ, hθ⟩
    refine ⟨(hoCat.map η).preimageIso θ, fun i q q₀ q₁ hi => ?_⟩
    refine (congrArg (· ≫ _) (map_id_homMk (X := classifying H) _)).trans
      (Eq.trans ?_ (congrArg (_ ≫ ·) (map_id_homMk (X := classifying H) (arrowOf (b i)))).symm)
    exact conj_preimage (hoCat.map η) θ (hθ i q q₀ q₁ hi)
  · have h' := conjugatesLoops_comp h η
    rwa [Category.id_comp] at h'

/-- The group acts on the value by its elements, and this is not the trivial action unless the
group is trivial. -/
theorem sendsLoopsTo_classifying_self_and_not_trivial [Nontrivial H] :
    symmMonoidalFun.SendsLoopsTo 0
        (symmMonoidalFun.ofNatTrans (𝟙 (classifyingGamma H))) (point H) (point H) (point H)
        (fun h q => q = loopOf h) (fun h : H => arrowOf h) ∧
      ¬ symmMonoidalFun.SendsLoopsTo 0
        (symmMonoidalFun.ofNatTrans (𝟙 (classifyingGamma H))) (point H) (point H) (point H)
        (fun h q => q = loopOf h) (fun _ : H => arrowOf 1) := by
  refine ⟨(sendsLoopsTo_classifying_iff id id).2 ⟨1, by simp⟩, fun h => ?_⟩
  obtain ⟨g, hg⟩ := exists_ne (1 : H)
  obtain ⟨c, hc⟩ := (sendsLoopsTo_classifying_iff id fun _ => 1).1 h
  exact hg (conj_eq_one_iff.1 (hc g).symm)

end ClassifyingTheory

end HigherCat.LoopActionSanity
