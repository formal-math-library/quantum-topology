/-
Morphisms of paths in the homotopy category: constants, triangles and naturality.
-/
import Canon.Lemmas.HigherCat.ClosedCellsResolution
import Canon.Lemmas.HigherCat.ClosedCellsValue
import Canon.Lemmas.HigherCat.GroupNerveArrows
import Canon.Lemmas.HigherCat.HoCat
import Canon.Lemmas.HigherCat.HoCatSegalSpace
import Canon.Lemmas.HigherCat.LoopActionUnit
import Canon.Lemmas.HigherCat.LoopingPath

/-!
# Morphisms of paths of objects

The morphism of the constant path is the identity, the three sides of a triangle of objects give
a composite, and maps of simplicial spaces carry the points of paths to those of their images.

## Main results

* `BraidedDualizability.FFT.homOfPath_const`, `homOfPath_comp`: identities and composites.
* `BraidedDualizability.FFT.pathPoint_comp_map`: naturality.
-/

namespace BraidedDualizability.FFT

universe v u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
  HigherCat HigherCat.NUpleSimplicialSpace

variable {n : ℕ} {X : NUpleSimplicialSpace.{u} (n + 1)}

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
  rw [c₁, c₂, c₃, hoCat.homMk_eq_of_isEquivalentObj (isEquivalentObj_of_nonempty_edge _ ⟨e⟩)] at k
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

end BraidedDualizability.FFT
