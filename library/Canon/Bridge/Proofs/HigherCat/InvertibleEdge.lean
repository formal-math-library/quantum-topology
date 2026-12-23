import Canon.Lemmas.HigherCat.InvertibleComponent
import Canon.Lemmas.HigherCat.SegalInverse
import Canon.Other.Proofs.HigherCategory.SegalSpace.Basic

/-!
# Invertible edges in the two parts of the library

`HigherCat.IsInvertible` asks for a right and a left inverse of the class of an edge between its
end points, `Canon.SimplicialSpace.IsInvertibleEdge` for two triangles having, up to paths of
edges, the edge as a side and a degenerate edge as the long side. When the levels are Kan
complexes the two conditions agree, by transport of composites along paths of objects.

## Main results

* `HigherCat.Bridge.isInvertibleEdge_iff`: the two conditions agree.
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory

namespace HigherCat.Bridge

variable (X : SimplicialObject SSet.{u})

section Transport

variable [SSet.KanComplex (X _⦋1⦌)] [SSet.KanComplex (X _⦋0⦌ ⊗ X _⦋0⦌)]

/-- Along the paths of end points of a path of edges, the class of the first edge goes to the
class of the last. -/
theorem pathEquiv_mk_point (σ : Δ[1] ⟶ X _⦋1⦌) {a b : (X _⦋1⦌) _⦋0⦌}
    (hσ₀ : intervalVertex 0 ≫ σ = SSet.const a) (hσ₁ : intervalVertex 1 ≫ σ = SSet.const b)
    {x y x' y' : (X _⦋0⦌) _⦋0⦌} (hx : edgeSource X a = x) (hy : edgeTarget X a = y)
    (hx' : edgeSource X b = x') (hy' : edgeTarget X b = y') (p q : Δ[1] ⟶ X _⦋0⦌)
    (hp : p = σ ≫ X.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
    (hq : q = σ ≫ X.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op)
    (hp₀ : intervalVertex 0 ≫ p = SSet.const x) (hp₁ : intervalVertex 1 ≫ p = SSet.const x')
    (hq₀ : intervalVertex 0 ≫ q = SSet.const y) (hq₁ : intervalVertex 1 ≫ q = SSet.const y') :
    mapSpace.pathEquiv X p q hp₀ hp₁ hq₀ hq₁ (SSet.π₀.mk (mapSpace.point X a hx hy)) =
      SSet.π₀.mk (mapSpace.point X b hx' hy') := by
  subst hx hy hx' hy'
  have gen : ∀ (γ : Δ[1] ⟶ X _⦋0⦌ ⊗ X _⦋0⦌)
      (_ : γ = σ ≫ lift (X.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
        (X.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op))
      (h₀ : lift (SSet.const (edgeSource X a)) (SSet.const (edgeTarget X a)) ≫ 𝟙 _ =
        intervalVertex 0 ≫ γ)
      (h₁ : lift (SSet.const (edgeSource X b)) (SSet.const (edgeTarget X b)) ≫ 𝟙 _ =
        intervalVertex 1 ≫ γ),
      hoPullback.pathEquiv _ γ h₀ h₁ (SSet.π₀.mk (mapSpace.ofEdge X a)) =
        SSet.π₀.mk (mapSpace.ofEdge X b) := by
    rintro γ rfl h₀ h₁
    exact hoPullback.pathEquiv_mk_lift _ σ hσ₀ hσ₁ h₀ h₁ (mapSpace.ofEdge_comm X a)
      (mapSpace.ofEdge_comm X b)
  exact gen _ (by rw [hp, hq, comp_lift]) _ _

variable [SSet.KanComplex (X _⦋2⦌)] [SSet.KanComplex (X _⦋0⦌ ⊗ (X _⦋0⦌ ⊗ X _⦋0⦌))]

/-- Having a right inverse is carried along paths of end points. -/
theorem exists_rightInverse_iff (p q : Δ[1] ⟶ X _⦋0⦌) {x y x' y' : (X _⦋0⦌) _⦋0⦌}
    (hp₀ : intervalVertex 0 ≫ p = SSet.const x) (hp₁ : intervalVertex 1 ≫ p = SSet.const x')
    (hq₀ : intervalVertex 0 ≫ q = SSet.const y) (hq₁ : intervalVertex 1 ≫ q = SSet.const y')
    (u : SSet.π₀ (mapSpace X x y)) :
    (∃ g, IsComposite X u g (SSet.π₀.mk (mapSpace.idPoint X x))) ↔
      ∃ g, IsComposite X (mapSpace.pathEquiv X p q hp₀ hp₁ hq₀ hq₁ u) g
        (SSet.π₀.mk (mapSpace.idPoint X x')) := by
  refine Equiv.exists_congr (mapSpace.pathEquiv X q p hq₀ hq₁ hp₀ hp₁) fun g => ?_
  rw [isComposite_pathEquiv_iff X p q p hp₀ hp₁ hq₀ hq₁ hp₀ hp₁,
    mapSpace.pathEquiv_mk_idPoint]

/-- Having a left inverse is carried along paths of end points. -/
theorem exists_leftInverse_iff (p q : Δ[1] ⟶ X _⦋0⦌) {x y x' y' : (X _⦋0⦌) _⦋0⦌}
    (hp₀ : intervalVertex 0 ≫ p = SSet.const x) (hp₁ : intervalVertex 1 ≫ p = SSet.const x')
    (hq₀ : intervalVertex 0 ≫ q = SSet.const y) (hq₁ : intervalVertex 1 ≫ q = SSet.const y')
    (u : SSet.π₀ (mapSpace X x y)) :
    (∃ g, IsComposite X g u (SSet.π₀.mk (mapSpace.idPoint X y))) ↔
      ∃ g, IsComposite X g (mapSpace.pathEquiv X p q hp₀ hp₁ hq₀ hq₁ u)
        (SSet.π₀.mk (mapSpace.idPoint X y')) := by
  refine Equiv.exists_congr (mapSpace.pathEquiv X q p hq₀ hq₁ hp₀ hp₁) fun g => ?_
  rw [isComposite_pathEquiv_iff X q p q hq₀ hq₁ hp₀ hp₁ hq₀ hq₁,
    mapSpace.pathEquiv_mk_idPoint]

end Transport

/-- The image of an end of a path of edges under a vertex map is the vertex of that end. -/
theorem intervalVertex_comp_vertex (σ : Δ[1] ⟶ X _⦋1⦌) (i : Fin 2) (j : Fin 2)
    {a : (X _⦋1⦌) _⦋0⦌} (h : intervalVertex i ≫ σ = SSet.const a) :
    intervalVertex i ≫ σ ≫ X.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ j).op =
      SSet.const ((X.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ j).op).app (op ⦋0⦌) a) := by
  rw [← Category.assoc, h, SSet.const_comp]

variable {X} (hX : ∀ m : ℕ, SSet.KanComplex (X _⦋m⦌))

include hX in
/-- A triangle whose long side is, up to a path, degenerate gives a right inverse of any edge
in the path component of its first side. -/
theorem exists_rightInverse_of_triangle (f : (X _⦋1⦌) _⦋0⦌) (s : (X _⦋2⦌) _⦋0⦌)
    (z : (X _⦋0⦌) _⦋0⦌) (h₂ : SSet.π₀.mk ((X.δ 2).app _ s) = SSet.π₀.mk f)
    (h₁ : SSet.π₀.mk ((X.δ 1).app _ s) = SSet.π₀.mk ((X.σ 0).app _ z)) :
    ∃ g, IsComposite X (SSet.π₀.mk (mapSpace.ofEdge X f)) g
      (SSet.π₀.mk (mapSpace.idPoint X (edgeSource X f))) := by
  have := hX 0
  have := hX 1
  have := hX 2
  have := kanComplex_tensor (X _⦋0⦌) (X _⦋0⦌)
  have := kanComplex_tensor (X _⦋0⦌) (X _⦋0⦌ ⊗ X _⦋0⦌)
  obtain ⟨e₁⟩ := nonempty_edge_of_π₀_mk_eq (X _⦋1⦌) h₁
  obtain ⟨e₂⟩ := nonempty_edge_of_π₀_mk_eq (X _⦋1⦌) h₂
  have a₀ := intervalVertex_zero_comp_edge e₁
  have a₁ := intervalVertex_one_comp_edge e₁
  have b₀ := intervalVertex_zero_comp_edge e₂
  have b₁ := intervalVertex_one_comp_edge e₂
  generalize SSet.yonedaEquiv.symm e₁.edge = σ at a₀ a₁
  generalize SSet.yonedaEquiv.symm e₂.edge = τ at b₀ b₁
  have s₂ : edgeSource X ((X.δ 2).app _ s) = triangleVertex X s 0 := edgeSource_δ X s 2
  have t₂ : edgeTarget X ((X.δ 2).app _ s) = triangleVertex X s 1 := edgeTarget_δ X s 2
  have s₀ : edgeSource X ((X.δ 0).app _ s) = triangleVertex X s 1 := edgeSource_δ X s 0
  have t₀ : edgeTarget X ((X.δ 0).app _ s) = triangleVertex X s 2 := edgeTarget_δ X s 0
  have s₁ : edgeSource X ((X.δ 1).app _ s) = triangleVertex X s 0 := edgeSource_δ X s 1
  have t₁ : edgeTarget X ((X.δ 1).app _ s) = triangleVertex X s 2 := edgeTarget_δ X s 1
  have hp₀ := (intervalVertex_comp_vertex X σ 0 0 a₀).trans
    (congrArg SSet.const s₁)
  have hp₁ := (intervalVertex_comp_vertex X σ 1 0 a₁).trans
    (congrArg SSet.const (mapSpace.edgeSource_σ X z))
  have hq₀ := (intervalVertex_comp_vertex X σ 0 1 a₀).trans
    (congrArg SSet.const t₁)
  have hq₁ := (intervalVertex_comp_vertex X σ 1 1 a₁).trans
    (congrArg SSet.const (mapSpace.edgeTarget_σ X z))
  have hc : ∀ i : Fin 2, intervalVertex i ≫ (SSet.const (triangleVertex X s 1) : Δ[1] ⟶ _) =
      SSet.const (triangleVertex X s 1) := fun i => SSet.comp_const _ _
  have hcomp : IsComposite X
      (SSet.π₀.mk (mapSpace.point X ((X.δ 2).app _ s)
        (x := triangleVertex X s 0) (y := triangleVertex X s 1)
        s₂ t₂))
      (SSet.π₀.mk (mapSpace.point X ((X.δ 0).app _ s)
        (x := triangleVertex X s 1) (y := triangleVertex X s 2)
        s₀ t₀))
      (SSet.π₀.mk (mapSpace.point X ((X.δ 1).app _ s)
        (x := triangleVertex X s 0) (y := triangleVertex X s 2)
        s₁ t₁)) :=
    ⟨compSpace.point X s rfl rfl rfl, by rw [compSpace.first_point],
      by rw [compSpace.second_point], by rw [compSpace.composite_point]⟩
  rw [isComposite_pathEquiv_iff X _ (SSet.const (triangleVertex X s 1)) _ hp₀ hp₁ (hc 0) (hc 1)
    hq₀ hq₁, pathEquiv_mk_point X σ a₀ a₁ _ _ (mapSpace.edgeSource_σ X z)
      (mapSpace.edgeTarget_σ X z) _ _ rfl rfl, ← mapSpace.idPoint_eq_point] at hcomp
  have key := (exists_rightInverse_iff X _ _ hp₀ hp₁ (hc 0) (hc 1) _).2 ⟨_, hcomp⟩
  rw [exists_rightInverse_iff X (τ ≫ X.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
    (τ ≫ X.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op)
    ((intervalVertex_comp_vertex X τ 0 0 b₀).trans (congrArg SSet.const s₂))
    (intervalVertex_comp_vertex X τ 1 0 b₁)
    ((intervalVertex_comp_vertex X τ 0 1 b₀).trans (congrArg SSet.const t₂))
    (intervalVertex_comp_vertex X τ 1 1 b₁),
    pathEquiv_mk_point X τ b₀ b₁ _ _ rfl rfl _ _ rfl rfl] at key
  exact key

include hX in
/-- A triangle whose long side is, up to a path, degenerate gives a left inverse of any edge
in the path component of its second side. -/
theorem exists_leftInverse_of_triangle (f : (X _⦋1⦌) _⦋0⦌) (s : (X _⦋2⦌) _⦋0⦌)
    (z : (X _⦋0⦌) _⦋0⦌) (h₀ : SSet.π₀.mk ((X.δ 0).app _ s) = SSet.π₀.mk f)
    (h₁ : SSet.π₀.mk ((X.δ 1).app _ s) = SSet.π₀.mk ((X.σ 0).app _ z)) :
    ∃ g, IsComposite X g (SSet.π₀.mk (mapSpace.ofEdge X f))
      (SSet.π₀.mk (mapSpace.idPoint X (edgeTarget X f))) := by
  have := hX 0
  have := hX 1
  have := hX 2
  have := kanComplex_tensor (X _⦋0⦌) (X _⦋0⦌)
  have := kanComplex_tensor (X _⦋0⦌) (X _⦋0⦌ ⊗ X _⦋0⦌)
  obtain ⟨e₁⟩ := nonempty_edge_of_π₀_mk_eq (X _⦋1⦌) h₁
  obtain ⟨e₀⟩ := nonempty_edge_of_π₀_mk_eq (X _⦋1⦌) h₀
  have a₀ := intervalVertex_zero_comp_edge e₁
  have a₁ := intervalVertex_one_comp_edge e₁
  have b₀ := intervalVertex_zero_comp_edge e₀
  have b₁ := intervalVertex_one_comp_edge e₀
  generalize SSet.yonedaEquiv.symm e₁.edge = σ at a₀ a₁
  generalize SSet.yonedaEquiv.symm e₀.edge = τ at b₀ b₁
  have s₂ : edgeSource X ((X.δ 2).app _ s) = triangleVertex X s 0 := edgeSource_δ X s 2
  have t₂ : edgeTarget X ((X.δ 2).app _ s) = triangleVertex X s 1 := edgeTarget_δ X s 2
  have s₀ : edgeSource X ((X.δ 0).app _ s) = triangleVertex X s 1 := edgeSource_δ X s 0
  have t₀ : edgeTarget X ((X.δ 0).app _ s) = triangleVertex X s 2 := edgeTarget_δ X s 0
  have s₁ : edgeSource X ((X.δ 1).app _ s) = triangleVertex X s 0 := edgeSource_δ X s 1
  have t₁ : edgeTarget X ((X.δ 1).app _ s) = triangleVertex X s 2 := edgeTarget_δ X s 1
  have hp₀ := (intervalVertex_comp_vertex X σ 0 0 a₀).trans
    (congrArg SSet.const s₁)
  have hp₁ := (intervalVertex_comp_vertex X σ 1 0 a₁).trans
    (congrArg SSet.const (mapSpace.edgeSource_σ X z))
  have hq₀ := (intervalVertex_comp_vertex X σ 0 1 a₀).trans
    (congrArg SSet.const t₁)
  have hq₁ := (intervalVertex_comp_vertex X σ 1 1 a₁).trans
    (congrArg SSet.const (mapSpace.edgeTarget_σ X z))
  have hc : ∀ i : Fin 2, intervalVertex i ≫ (SSet.const (triangleVertex X s 1) : Δ[1] ⟶ _) =
      SSet.const (triangleVertex X s 1) := fun i => SSet.comp_const _ _
  have hcomp : IsComposite X
      (SSet.π₀.mk (mapSpace.point X ((X.δ 2).app _ s)
        (x := triangleVertex X s 0) (y := triangleVertex X s 1)
        s₂ t₂))
      (SSet.π₀.mk (mapSpace.point X ((X.δ 0).app _ s)
        (x := triangleVertex X s 1) (y := triangleVertex X s 2)
        s₀ t₀))
      (SSet.π₀.mk (mapSpace.point X ((X.δ 1).app _ s)
        (x := triangleVertex X s 0) (y := triangleVertex X s 2)
        s₁ t₁)) :=
    ⟨compSpace.point X s rfl rfl rfl, by rw [compSpace.first_point],
      by rw [compSpace.second_point], by rw [compSpace.composite_point]⟩
  rw [isComposite_pathEquiv_iff X _ (SSet.const (triangleVertex X s 1)) _ hp₀ hp₁ (hc 0) (hc 1)
    hq₀ hq₁, pathEquiv_mk_point X σ a₀ a₁ _ _ (mapSpace.edgeSource_σ X z)
      (mapSpace.edgeTarget_σ X z) _ _ rfl rfl, ← mapSpace.idPoint_eq_point] at hcomp
  have key := (exists_leftInverse_iff X _ _ (hc 0) (hc 1) hq₀ hq₁ _).2 ⟨_, hcomp⟩
  rw [exists_leftInverse_iff X (τ ≫ X.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
    (τ ≫ X.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op)
    ((intervalVertex_comp_vertex X τ 0 0 b₀).trans (congrArg SSet.const s₀))
    (intervalVertex_comp_vertex X τ 1 0 b₁)
    ((intervalVertex_comp_vertex X τ 0 1 b₀).trans (congrArg SSet.const t₀))
    (intervalVertex_comp_vertex X τ 1 1 b₁),
    pathEquiv_mk_point X τ b₀ b₁ _ _ rfl rfl _ _ rfl rfl] at key
  exact key

/-- A map carries vertices in one path component to vertices in one path component. -/
theorem π₀_mk_app_eq {A B : SSet.{u}} (φ : A ⟶ B) {a b : A _⦋0⦌}
    (h : SSet.π₀.mk a = SSet.π₀.mk b) :
    SSet.π₀.mk (φ.app _ a) = SSet.π₀.mk (φ.app _ b) := by
  rw [← SSet.mapπ₀_mk, ← SSet.mapπ₀_mk, h]

/-- The edge underlying the point of an edge is the edge. -/
theorem fst_app_ofEdge (e : (X _⦋1⦌) _⦋0⦌) :
    (hoPullback.fst _ _).app (op ⦋0⦌) (mapSpace.ofEdge X e) = e :=
  (congrArg SSet.yonedaEquiv (hoPullback.lift_fst _)).trans (SSet.yonedaEquiv_const e)

/-- The edge underlying an identity point is degenerate. -/
theorem fst_app_idPoint (x : (X _⦋0⦌) _⦋0⦌) :
    (hoPullback.fst _ _).app (op ⦋0⦌) (mapSpace.idPoint X x) = (X.σ 0).app (op ⦋0⦌) x :=
  (congrArg SSet.yonedaEquiv (hoPullback.lift_fst _)).trans (SSet.yonedaEquiv_const _)

include hX in
/-- An edge has a right and a left inverse exactly when it is an invertible edge in the sense
of the other part of the library. -/
theorem isInvertibleEdge_iff (f : (X _⦋1⦌) _⦋0⦌) :
    Canon.SimplicialSpace.IsInvertibleEdge X f ↔ IsInvertible X f := by
  constructor
  · rintro ⟨⟨s, z, h₂, h₁⟩, t, z', h₀, h₁'⟩
    exact ⟨exists_rightInverse_of_triangle hX f s z h₂ h₁,
      exists_leftInverse_of_triangle hX f t z' h₀ h₁'⟩
  · rintro ⟨⟨g, s, h₂, -, h₁⟩, ⟨h, t, -, h₀, h₁'⟩⟩
    refine ⟨⟨(hoPullback.fst _ _).app _ s, edgeSource X f, ?_, ?_⟩,
      (hoPullback.fst _ _).app _ t, edgeTarget X f, ?_, ?_⟩
    · exact (congrArg SSet.π₀.mk (hoPullback.map_fst_app _ _ _ _ _ _ s).symm).trans
        ((π₀_mk_app_eq _ h₂).trans (congrArg SSet.π₀.mk (fst_app_ofEdge f)))
    · exact (congrArg SSet.π₀.mk (hoPullback.map_fst_app _ _ _ _ _ _ s).symm).trans
        ((π₀_mk_app_eq _ h₁).trans (congrArg SSet.π₀.mk (fst_app_idPoint _)))
    · exact (congrArg SSet.π₀.mk (hoPullback.map_fst_app _ _ _ _ _ _ t).symm).trans
        ((π₀_mk_app_eq _ h₀).trans (congrArg SSet.π₀.mk (fst_app_ofEdge f)))
    · exact (congrArg SSet.π₀.mk (hoPullback.map_fst_app _ _ _ _ _ _ t).symm).trans
        ((π₀_mk_app_eq _ h₁').trans (congrArg SSet.π₀.mk (fst_app_idPoint _)))

end HigherCat.Bridge
