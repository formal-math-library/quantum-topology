import Canon.Lemmas.HigherCat.PathArrow

/-!
# Arrows of the homotopy category from paths of objects

The homotopy category of a simplicial space has arrows that come from paths of objects:
`HigherCat.HoArrow.ofLegs` is the degenerate arrow on a vertex `v` together with two edges of the
space of objects starting at `v`. Two such arrows with the same vertex compose by dropping the
common edge, an edge taken twice gives an identity, and maps of simplicial spaces carry them to
arrows of the same kind.

## Main definitions and statements

* `HigherCat.HoArrow.ofPaths`, `HigherCat.HoArrow.ofLegs`: arrows of the homotopy category from
  paths of objects; `HigherCat.HoArrow.isComposite_ofLegs`, `HigherCat.HoArrow.ofLegs_self`,
  `HigherCat.HoArrow.map_ofLegs`.
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory

namespace HigherCat

open NUpleSimplicialSpace

section Legs

variable (X : SimplicialObject SSet.{u}) {X' : SimplicialObject SSet.{u}}

/-- The arrow of the homotopy category of a simplicial space given by an arrow `a` together with
a path of objects from the source of `a` to `x` and a path from its target to `y`: an arrow
from `x` to `y`. -/
noncomputable def HoArrow.ofPaths {x y : (X _⦋0⦌) _⦋0⦌} (a : (X _⦋1⦌) _⦋0⦌)
    (p q : Δ[1] ⟶ X _⦋0⦌)
    (hp₀ : intervalVertex 0 ≫ p = SSet.const (edgeSource X a))
    (hp₁ : intervalVertex 1 ≫ p = SSet.const x)
    (hq₀ : intervalVertex 0 ≫ q = SSet.const (edgeTarget X a))
    (hq₁ : intervalVertex 1 ≫ q = SSet.const y) : HoArrow X :=
  ⟨x, y, SSet.π₀.mk (SSet.yonedaEquiv (mapSpace.pathPoint X a p q hp₀ hp₁ hq₀ hq₁))⟩

variable {X}

/-- The arrow of an arrow with two paths depends only on the arrow and the paths. -/
theorem HoArrow.ofPaths_congr {x y x' y' : (X _⦋0⦌) _⦋0⦌} {a a' : (X _⦋1⦌) _⦋0⦌}
    {p q p' q' : Δ[1] ⟶ X _⦋0⦌} (ha : a = a') (hp : p = p') (hq : q = q')
    (hp₀ : intervalVertex 0 ≫ p = SSet.const (edgeSource X a))
    (hp₁ : intervalVertex 1 ≫ p = SSet.const x)
    (hq₀ : intervalVertex 0 ≫ q = SSet.const (edgeTarget X a))
    (hq₁ : intervalVertex 1 ≫ q = SSet.const y)
    (hp₀' : intervalVertex 0 ≫ p' = SSet.const (edgeSource X a'))
    (hp₁' : intervalVertex 1 ≫ p' = SSet.const x')
    (hq₀' : intervalVertex 0 ≫ q' = SSet.const (edgeTarget X a'))
    (hq₁' : intervalVertex 1 ≫ q' = SSet.const y') :
    HoArrow.ofPaths X a p q hp₀ hp₁ hq₀ hq₁ = HoArrow.ofPaths X a' p' q' hp₀' hp₁' hq₀' hq₁' := by
  subst ha hp hq
  obtain rfl : x = x' := by
    have h := congrArg SSet.yonedaEquiv (hp₁.symm.trans hp₁')
    rwa [SSet.yonedaEquiv_const, SSet.yonedaEquiv_const] at h
  obtain rfl : y = y' := by
    have h := congrArg SSet.yonedaEquiv (hq₁.symm.trans hq₁')
    rwa [SSet.yonedaEquiv_const, SSet.yonedaEquiv_const] at h
  rfl

/-- A map of simplicial spaces sends the arrow of an arrow with two paths to the arrow of the
images. -/
theorem HoArrow.map_ofPaths (φ : X ⟶ X') {x y : (X _⦋0⦌) _⦋0⦌} (a : (X _⦋1⦌) _⦋0⦌)
    (p q : Δ[1] ⟶ X _⦋0⦌)
    (hp₀ : intervalVertex 0 ≫ p = SSet.const (edgeSource X a))
    (hp₁ : intervalVertex 1 ≫ p = SSet.const x)
    (hq₀ : intervalVertex 0 ≫ q = SSet.const (edgeTarget X a))
    (hq₁ : intervalVertex 1 ≫ q = SSet.const y) :
    (HoArrow.ofPaths X a p q hp₀ hp₁ hq₀ hq₁).map φ =
      HoArrow.ofPaths X' ((φ.app (op ⦋1⦌)).app (op ⦋0⦌) a) (p ≫ φ.app (op ⦋0⦌))
        (q ≫ φ.app (op ⦋0⦌))
        (by rw [← Category.assoc, hp₀, SSet.const_comp, edgeSource_map])
        (by rw [← Category.assoc, hp₁, SSet.const_comp])
        (by rw [← Category.assoc, hq₀, SSet.const_comp, edgeTarget_map])
        (by rw [← Category.assoc, hq₁, SSet.const_comp]) := by
  unfold HoArrow.ofPaths HoArrow.map
  dsimp only
  rw [SSet.mapπ₀_mk]
  congr 3
  refine (SSet.yonedaEquiv_comp _ _).symm.trans (congrArg SSet.yonedaEquiv ?_)
  refine (hoPullback.mk_map _ _ _ _ _ _ _ _ _ _).trans
    (hoPullback.mk_congr _ _ (SSet.const_comp _ _) (Category.comp_id _) ?_)
  rw [pathSpace.ofHom_map, lift_map]

/-- A triangle of a simplicial space with paths of objects from its three vertices to `x`, `y`
and `z` composes the arrows of its faces `d₂` and `d₀`, with these paths, to the arrow of its
face `d₁`. -/
theorem HoArrow.isComposite_ofPaths {x y z : (X _⦋0⦌) _⦋0⦌} (t : (X _⦋2⦌) _⦋0⦌)
    (p q r : Δ[1] ⟶ X _⦋0⦌)
    (hp₀ : intervalVertex 0 ≫ p = SSet.const (triangleVertex X t 0))
    (hp₁ : intervalVertex 1 ≫ p = SSet.const x)
    (hq₀ : intervalVertex 0 ≫ q = SSet.const (triangleVertex X t 1))
    (hq₁ : intervalVertex 1 ≫ q = SSet.const y)
    (hr₀ : intervalVertex 0 ≫ r = SSet.const (triangleVertex X t 2))
    (hr₁ : intervalVertex 1 ≫ r = SSet.const z) :
    HoArrow.IsComposite
      (HoArrow.ofPaths X ((X.δ 2).app (op ⦋0⦌) t) p q
        (hp₀.trans (congrArg SSet.const (edgeSource_δ X t 2).symm)) hp₁
        (hq₀.trans (congrArg SSet.const (edgeTarget_δ X t 2).symm)) hq₁)
      (HoArrow.ofPaths X ((X.δ 0).app (op ⦋0⦌) t) q r
        (hq₀.trans (congrArg SSet.const (edgeSource_δ X t 0).symm)) hq₁
        (hr₀.trans (congrArg SSet.const (edgeTarget_δ X t 0).symm)) hr₁)
      (HoArrow.ofPaths X ((X.δ 1).app (op ⦋0⦌) t) p r
        (hp₀.trans (congrArg SSet.const (edgeSource_δ X t 1).symm)) hp₁
        (hr₀.trans (congrArg SSet.const (edgeTarget_δ X t 1).symm)) hr₁) :=
  ⟨x, y, z, _, _, _,
    ⟨SSet.yonedaEquiv (compSpace.pathPoint X t p q r hp₀ hp₁ hq₀ hq₁ hr₀ hr₁),
      congrArg SSet.π₀.mk ((SSet.yonedaEquiv_comp _ _).symm.trans (congrArg SSet.yonedaEquiv
        (compSpace.pathPoint_first X t p q r hp₀ hp₁ hq₀ hq₁ hr₀ hr₁))),
      congrArg SSet.π₀.mk ((SSet.yonedaEquiv_comp _ _).symm.trans (congrArg SSet.yonedaEquiv
        (compSpace.pathPoint_second X t p q r hp₀ hp₁ hq₀ hq₁ hr₀ hr₁))),
      congrArg SSet.π₀.mk ((SSet.yonedaEquiv_comp _ _).symm.trans (congrArg SSet.yonedaEquiv
        (compSpace.pathPoint_composite X t p q r hp₀ hp₁ hq₀ hq₁ hr₀ hr₁)))⟩,
    rfl, rfl, rfl⟩

variable (X) in
/-- The arrow of the homotopy category of a simplicial space given by two edges `s` and `t` of
the space of objects that start at the same vertex: the degenerate arrow on that vertex, with
`s` and `t` as its two paths. It goes from the end of `s` to the end of `t`. -/
noncomputable def HoArrow.ofLegs (s t : (X _⦋0⦌) _⦋1⦌)
    (h : (X _⦋0⦌).δ 1 s = (X _⦋0⦌).δ 1 t) : HoArrow X :=
  HoArrow.ofPaths X ((X.σ 0).app (op ⦋0⦌) ((X _⦋0⦌).δ 1 s)) (SSet.yonedaEquiv.symm s)
    (SSet.yonedaEquiv.symm t)
    (by
      rw [mapSpace.edgeSource_σ]
      exact intervalVertex_zero_comp_edge (SSet.Edge.mk s rfl rfl))
    (intervalVertex_one_comp_edge (SSet.Edge.mk s rfl rfl))
    (by
      rw [mapSpace.edgeTarget_σ, h]
      exact intervalVertex_zero_comp_edge (SSet.Edge.mk t rfl rfl))
    (intervalVertex_one_comp_edge (SSet.Edge.mk t rfl rfl))

/-- The arrow of two edges depends only on the edges. -/
theorem HoArrow.ofLegs_congr {s t s' t' : (X _⦋0⦌) _⦋1⦌} (hs : s = s') (ht : t = t')
    (h : (X _⦋0⦌).δ 1 s = (X _⦋0⦌).δ 1 t) (h' : (X _⦋0⦌).δ 1 s' = (X _⦋0⦌).δ 1 t') :
    HoArrow.ofLegs X s t h = HoArrow.ofLegs X s' t' h' := by
  subst hs ht
  rfl

/-- Arrows of edges with a common start compose by dropping the middle edge. -/
theorem HoArrow.isComposite_ofLegs (s t r : (X _⦋0⦌) _⦋1⦌)
    (h : (X _⦋0⦌).δ 1 s = (X _⦋0⦌).δ 1 t) (h' : (X _⦋0⦌).δ 1 t = (X _⦋0⦌).δ 1 r) :
    HoArrow.IsComposite (HoArrow.ofLegs X s t h) (HoArrow.ofLegs X t r h')
      (HoArrow.ofLegs X s r (h.trans h')) := by
  have hv : ∀ j : Fin 3, triangleVertex X ((X.σ 0).app (op ⦋0⦌)
      ((X.σ 0).app (op ⦋0⦌) ((X _⦋0⦌).δ 1 s))) j = (X _⦋0⦌).δ 1 s := by
    intro j
    have hj : SimplexCategory.const ⦋0⦌ ⦋2⦌ j ≫ SimplexCategory.σ (0 : Fin 2) ≫
        SimplexCategory.σ (0 : Fin 1) = 𝟙 ⦋0⦌ := Subsingleton.elim _ _
    simp only [triangleVertex, SimplicialObject.σ, ← NatTrans.comp_app_apply, ← Functor.map_comp,
      ← op_comp, hj, op_id, X.map_id]
    rfl
  have key := HoArrow.isComposite_ofPaths (X := X)
    ((X.σ 0).app (op ⦋0⦌) ((X.σ 0).app (op ⦋0⦌) ((X _⦋0⦌).δ 1 s)))
    (SSet.yonedaEquiv.symm s) (SSet.yonedaEquiv.symm t) (SSet.yonedaEquiv.symm r)
    (by rw [hv]; exact intervalVertex_zero_comp_edge (SSet.Edge.mk s rfl rfl))
    (intervalVertex_one_comp_edge (SSet.Edge.mk s rfl rfl))
    (by rw [hv, h]; exact intervalVertex_zero_comp_edge (SSet.Edge.mk t rfl rfl))
    (intervalVertex_one_comp_edge (SSet.Edge.mk t rfl rfl))
    (by rw [hv, h, h']; exact intervalVertex_zero_comp_edge (SSet.Edge.mk r rfl rfl))
    (intervalVertex_one_comp_edge (SSet.Edge.mk r rfl rfl))
  unfold HoArrow.ofLegs
  convert key using 1
  · exact HoArrow.ofPaths_congr (δ_σ_σ _ 2).symm rfl rfl _ _ _ _ _ _ _ _
  · exact HoArrow.ofPaths_congr ((congrArg _ h.symm).trans (δ_σ_σ _ 0).symm) rfl rfl _ _ _ _ _ _ _ _
  · exact HoArrow.ofPaths_congr (δ_σ_σ _ 1).symm rfl rfl _ _ _ _ _ _ _ _

/-- The arrow of an edge `s` taken twice is the identity arrow of the end of `s`: it is joined
to the identity by sliding the degenerate arrow along `s`. -/
theorem HoArrow.ofLegs_self (s : (X _⦋0⦌) _⦋1⦌) {x : (X _⦋0⦌) _⦋0⦌}
    (hx : (X _⦋0⦌).δ 0 s = x) : HoArrow.ofLegs X s s rfl = HoArrow.id x := by
  subst hx
  have h₀ := intervalVertex_zero_comp_edge (SSet.Edge.mk s rfl rfl)
  have h₁ := intervalVertex_one_comp_edge (SSet.Edge.mk s rfl rfl)
  have e := edgeOfEndpoints (mapSpace.pathEdge X (SSet.yonedaEquiv.symm s) h₁)
    (mapSpace.vertex_zero_comp_pathEdge X _ h₀ h₁) (mapSpace.vertex_one_comp_pathEdge X _ h₁)
  exact congrArg (fun c => (⟨_, _, c⟩ : HoArrow X)) (SSet.π₀.sound e)

/-- A map of simplicial spaces sends the arrow of two edges to the arrow of their images. -/
theorem HoArrow.map_ofLegs (φ : X ⟶ X') (s t : (X _⦋0⦌) _⦋1⦌)
    (h : (X _⦋0⦌).δ 1 s = (X _⦋0⦌).δ 1 t) :
    (HoArrow.ofLegs X s t h).map φ =
      HoArrow.ofLegs X' ((φ.app (op ⦋0⦌)).app (op ⦋1⦌) s) ((φ.app (op ⦋0⦌)).app (op ⦋1⦌) t)
        (by
          have hn := fun w => congrArg (fun f => f w)
            ((φ.app (op ⦋0⦌)).naturality (SimplexCategory.δ (1 : Fin 2)).op)
          exact ((hn s).symm.trans (congrArg ((φ.app (op ⦋0⦌)).app (op ⦋0⦌)) h)).trans (hn t)) := by
  have hn := fun w => congrArg (fun f => f w)
    ((φ.app (op ⦋0⦌)).naturality (SimplexCategory.δ (1 : Fin 2)).op)
  have hσ := fun w => congrArg (fun f => f.app (op ⦋0⦌) w)
    (φ.naturality (SimplexCategory.σ (0 : Fin 1)).op)
  refine (HoArrow.map_ofPaths φ _ _ _ _ _ _ _).trans (HoArrow.ofPaths_congr ?_
    (SSet.yonedaEquiv_symm_comp _ _) (SSet.yonedaEquiv_symm_comp _ _) _ _ _ _ _ _ _ _)
  exact (hσ _).trans (congrArg ((X'.σ 0).app (op ⦋0⦌)) (hn s))

end Legs

end HigherCat
