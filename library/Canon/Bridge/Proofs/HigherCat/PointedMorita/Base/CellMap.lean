import Canon.Bridge.Proofs.HigherCat.PointedMorita.Base.Transport
import Canon.Lemmas.HigherCat.HoArrow

/-!
# Images of cells under maps of pinned bisimplicial spaces

A map of pinned bisimplicial spaces sends cells to cells, compatibly with faces and horizontal
composition, hence sends units and counits with the triangle identities to such.  The cells between
the edges of the degenerate simplex on a point form a commutative monoid, in which composition and
horizontal composition agree.

## Main definitions and results

* `HigherCat.Bridge.IsPinned.mapCell`, with `mapCell_hcomp`, `mapCell_leftZigzag`
* `HigherCat.Bridge.IsPinned.IsTriangleData.map`
* `HigherCat.Bridge.IsPinned.toPointEnd`, with `toPointEnd_hcomp`, `pointEnd_comm`
-/

universe u

open CategoryTheory Simplicial Opposite

namespace HigherCat.Bridge

variable {W W' : SimplicialObject (SimplicialObject SSet.{u})}

/-- The image of a point of a level under a map of bisimplicial spaces. -/
abbrev mapPoint (φ : W ⟶ W') {a : ℕ} (x : levelPoint W a) : levelPoint W' a :=
  ((φ.app (op ⦋a⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) x

/-- Images commute with operators. -/
theorem levelMap_mapPoint (φ : W ⟶ W') {a c : ℕ} (θ : ⦋c⦌ ⟶ ⦋a⦌) (x : levelPoint W a) :
    levelMap θ (mapPoint φ x) = mapPoint φ (levelMap θ x) :=
  (congrArg (fun f => (f.app (op ⦋0⦌)).app (op ⦋0⦌) x) (φ.naturality θ.op)).symm

/-- The degenerate simplex on a point. -/
abbrev pointSimplex (N : ℕ) (x : levelPoint W 0) : levelPoint W N :=
  levelMap (SimplexCategory.const ⦋N⦌ ⦋0⦌ 0) x

/-- The images of a degenerate simplex are degenerate. -/
theorem levelMap_pointSimplex {N M : ℕ} (θ : ⦋M⦌ ⟶ ⦋N⦌) (x : levelPoint W 0) :
    levelMap θ (pointSimplex N x) = pointSimplex M x :=
  IsPinned.levelMap_levelMap (Subsingleton.elim _ _) x

/-- The edges of a degenerate simplex are degenerate. -/
theorem edgeOf_pointSimplex {N : ℕ} (x : levelPoint W 0) (i j : Fin (N + 1)) :
    edgeOf W (pointSimplex N x) i j = pointSimplex 1 x :=
  levelMap_pointSimplex _ x

namespace IsPinned

variable (hW : IsPinned W) (hW' : IsPinned W') (φ : W ⟶ W')

/-- The image of a cell, between given names of the images of its ends. -/
noncomputable def mapCell {a : ℕ} {x y : levelPoint W a} {x' y' : levelPoint W' a}
    (hx : mapPoint φ x = x') (hy : mapPoint φ y = y') (f : hW.Cell x y) : hW'.Cell x' y' := by
  subst hx hy
  exact (HoPoint.map (φ.app (op ⦋a⦌))).map f

variable {a c : ℕ} {x y z : levelPoint W a} {x' y' z' : levelPoint W' a}
  {hx : mapPoint φ x = x'} {hy : mapPoint φ y = y'} {hz : mapPoint φ z = z'}

/-- The arrow of the image of a cell is the image of its arrow. -/
theorem arrow_mapCell (f : hW.Cell x y) :
    HoPoint.arrow (hW.mapCell hW' φ hx hy f) = (HoPoint.arrow f).map (φ.app (op ⦋a⦌)) := by
  subst hx hy
  rfl

/-- Images of composites are composites of images. -/
theorem mapCell_comp (f : hW.Cell x y) (g : hW.Cell y z) :
    hW.mapCell hW' φ hx hz (f ≫ g) =
      hW.mapCell hW' φ hx hy f ≫ hW.mapCell hW' φ hy hz g := by
  subst hx hy hz
  exact (HoPoint.map (φ.app (op ⦋a⦌))).map_comp f g

/-- Images of identities are identities. -/
theorem mapCell_id : hW.mapCell hW' φ hx hx (𝟙 (⟨x⟩ : HoPoint (hW.segal a))) = 𝟙 _ := by
  subst hx
  exact (HoPoint.map (φ.app (op ⦋a⦌))).map_id _

/-- Images of invertible cells are invertible. -/
theorem isIso_mapCell (f : hW.Cell x y) [IsIso f] : IsIso (hW.mapCell hW' φ hx hy f) :=
  ⟨hW.mapCell hW' φ hy hx (inv f),
    by rw [← mapCell_comp, IsIso.hom_inv_id, mapCell_id],
    by rw [← mapCell_comp, IsIso.inv_hom_id, mapCell_id]⟩

/-- Images commute with faces. -/
theorem mapCell_face (θ : ⦋c⦌ ⟶ ⦋a⦌) {x₁ y₁ : levelPoint W c} {x₁' y₁' : levelPoint W' c}
    (h₁ : levelMap θ x = x₁) (h₂ : levelMap θ y = y₁) (k₁ : mapPoint φ x₁ = x₁')
    (k₂ : mapPoint φ y₁ = y₁') (l₁ : levelMap θ x' = x₁') (l₂ : levelMap θ y' = y₁')
    (f : hW.Cell x y) :
    hW.mapCell hW' φ k₁ k₂ (hW.face θ h₁ h₂ f) =
      hW'.face θ l₁ l₂ (hW.mapCell hW' φ hx hy f) := by
  apply HoPoint.arrow_injective
  rw [arrow_mapCell, arrow_face, arrow_face, arrow_mapCell, HoArrow.map_map, HoArrow.map_map,
    φ.naturality θ.op]

section Simplex

variable {N : ℕ} {ω : levelPoint W N}

/-- The name of the image of an edge of a simplex. -/
theorem mapPoint_edgeOf (ω : levelPoint W N) (i j : Fin (N + 1)) :
    mapPoint φ (edgeOf W ω i j) = edgeOf W' (mapPoint φ ω) i j :=
  (levelMap_mapPoint φ _ ω).symm

/-- The name of the image of a triangle of a simplex. -/
theorem mapPoint_triangleOf (ω : levelPoint W N) (i j k : Fin (N + 1)) :
    mapPoint φ (triangleOf W ω i j k) = triangleOf W' (mapPoint φ ω) i j k :=
  (levelMap_mapPoint φ _ ω).symm

/-- The image of a cell between edges of a simplex. -/
noncomputable def mapEdge {i j i' j' : Fin (N + 1)}
    (f : hW.Cell (edgeOf W ω i j) (edgeOf W ω i' j')) :
    hW'.Cell (edgeOf W' (mapPoint φ ω) i j) (edgeOf W' (mapPoint φ ω) i' j') :=
  hW.mapCell hW' φ (mapPoint_edgeOf φ ω i j) (mapPoint_edgeOf φ ω i' j') f

/-- The arrow of the image of a cell between edges is the image of its arrow. -/
theorem arrow_mapEdge {i j i' j' : Fin (N + 1)}
    (f : hW.Cell (edgeOf W ω i j) (edgeOf W ω i' j')) :
    HoPoint.arrow (hW.mapEdge hW' φ f) = (HoPoint.arrow f).map (φ.app (op ⦋1⦌)) :=
  hW.arrow_mapCell hW' φ f

/-- Images of identities between edges are identities. -/
theorem mapEdge_id (i j : Fin (N + 1)) :
    hW.mapEdge hW' φ (𝟙 (⟨edgeOf W ω i j⟩ : HoPoint (hW.segal 1))) = 𝟙 _ :=
  hW.mapCell_id hW' φ

/-- Images of composites between edges are composites of images. -/
theorem mapEdge_comp {i j i' j' i'' j'' : Fin (N + 1)}
    (f : hW.Cell (edgeOf W ω i j) (edgeOf W ω i' j'))
    (g : hW.Cell (edgeOf W ω i' j') (edgeOf W ω i'' j'')) :
    hW.mapEdge hW' φ (f ≫ g) = hW.mapEdge hW' φ f ≫ hW.mapEdge hW' φ g :=
  hW.mapCell_comp hW' φ f g

/-- Images of inverses between edges are inverses of images. -/
theorem mapEdge_inv {i j i' j' : Fin (N + 1)}
    (f : hW.Cell (edgeOf W ω i j) (edgeOf W ω i' j')) [IsIso f] [IsIso (hW.mapEdge hW' φ f)] :
    hW.mapEdge hW' φ (inv f) = inv (hW.mapEdge hW' φ f) := by
  refine IsIso.eq_inv_of_hom_inv_id ?_
  rw [← mapEdge_comp, IsIso.hom_inv_id, mapEdge_id]

variable {i j k i' j' k' : Fin (N + 1)} {hij : i ≤ j} {hjk : j ≤ k} {hij' : i' ≤ j'}
  {hjk' : j' ≤ k'} {α : hW.Cell (edgeOf W ω i j) (edgeOf W ω i' j')}
  {β : hW.Cell (edgeOf W ω j k) (edgeOf W ω j' k')}

/-- Images of horizontal composites are horizontal composites of images. -/
theorem mapCell_hcomp :
    hW.mapEdge hW' φ (hW.hcomp hij hjk hij' hjk' α β) =
      hW'.hcomp hij hjk hij' hjk' (hW.mapEdge hW' φ α) (hW.mapEdge hW' φ β) := by
  rw [hW'.hcomp_eq_face (hW.mapCell hW' φ (mapPoint_triangleOf φ ω i j k)
    (mapPoint_triangleOf φ ω i' j' k') (hW.fillTriangle hij hjk hij' hjk' α β))]
  · exact hW.mapCell_face hW' φ _ _ _ _ _ _ _ _
  · rw [← hW.mapCell_face hW' φ _ (levelMap_δ_two ω i j k) (levelMap_δ_two ω i' j' k')
      (mapPoint_edgeOf φ ω i j) (mapPoint_edgeOf φ ω i' j'), hW.face_fillTriangle.1]
    rfl
  · rw [← hW.mapCell_face hW' φ _ (levelMap_δ_zero ω hij hjk) (levelMap_δ_zero ω hij' hjk')
      (mapPoint_edgeOf φ ω j k) (mapPoint_edgeOf φ ω j' k'), hW.face_fillTriangle.2]
    rfl

/-- Images of degenerate cells are degenerate cells. -/
theorem mapCell_degenerateCell (i i' : Fin (N + 1))
    (κ : hW.Cell (levelMap (SimplexCategory.const ⦋0⦌ ⦋N⦌ i) ω)
      (levelMap (SimplexCategory.const ⦋0⦌ ⦋N⦌ i') ω))
    (κ' : hW'.Cell (levelMap (SimplexCategory.const ⦋0⦌ ⦋N⦌ i) (mapPoint φ ω))
      (levelMap (SimplexCategory.const ⦋0⦌ ⦋N⦌ i') (mapPoint φ ω))) :
    hW.mapEdge hW' φ (hW.degenerateCell i i' κ) = hW'.degenerateCell i i' κ' := by
  rw [hW'.cell_zero_eq κ' (hW.mapCell hW' φ (levelMap_mapPoint φ _ ω).symm
    (levelMap_mapPoint φ _ ω).symm κ)]
  exact hW.mapCell_face hW' φ _ _ _ _ _ _ _ _

end Simplex

section Four

variable {ω : levelPoint W 4} (a : hW.Cell (edgeOf W ω 1 2) (edgeOf W ω 3 4))
  (b : hW.Cell (edgeOf W ω 0 1) (edgeOf W ω 2 3)) [IsIso a] [IsIso b]
  (η : hW.Cell (edgeOf W ω 1 1) (edgeOf W ω 1 3)) (ε : hW.Cell (edgeOf W ω 0 2) (edgeOf W ω 2 2))
  [IsIso (hW.mapEdge hW' φ a)] [IsIso (hW.mapEdge hW' φ b)]

/-- The image of the left zigzag is the left zigzag of the images. -/
theorem mapCell_leftZigzag :
    hW.mapEdge hW' φ (hW.leftZigzag a b η ε) =
      hW'.leftZigzag (hW.mapEdge hW' φ a) (hW.mapEdge hW' φ b) (hW.mapEdge hW' φ η)
        (hW.mapEdge hW' φ ε) := by
  rw [leftZigzag, leftZigzag, mapEdge_comp, hW.mapCell_hcomp hW' φ, hW.mapCell_hcomp hW' φ,
    copyCounit, copyCounit, mapEdge_comp, mapEdge_comp, hW.mapCell_hcomp hW' φ, mapEdge_id,
    mapEdge_id, mapEdge_inv, mapEdge_inv, sourceCell, hW.mapCell_degenerateCell hW' φ]
  rfl

/-- The image of the right zigzag is the right zigzag of the images. -/
theorem mapCell_rightZigzag :
    hW.mapEdge hW' φ (hW.rightZigzag η ε) =
      hW'.rightZigzag (hW.mapEdge hW' φ η) (hW.mapEdge hW' φ ε) := by
  rw [rightZigzag, rightZigzag, mapEdge_comp, hW.mapCell_hcomp hW' φ, hW.mapCell_hcomp hW' φ,
    mapEdge_id, mapEdge_id]

variable {a b η ε}

/-- Images of units and counits with the triangle identities are such. -/
theorem IsTriangleData.map (h : hW.IsTriangleData a b η ε) :
    hW'.IsTriangleData (hW.mapEdge hW' φ a) (hW.mapEdge hW' φ b) (hW.mapEdge hW' φ η)
      (hW.mapEdge hW' φ ε) :=
  ⟨by rw [← hW.mapCell_leftZigzag hW' φ, ← mapEdge_comp, h.left, mapEdge_id],
    by rw [← hW.mapCell_rightZigzag hW' φ, h.right]⟩

end Four

section Point

variable {N : ℕ} (x : levelPoint W 0)

/-- The endomorphisms of the degenerate edge on a point. -/
abbrev PointEnd (hW : IsPinned W) (x : levelPoint W 0) : Type u :=
  hW.Cell (pointSimplex 1 x) (pointSimplex 1 x)

variable {x} {i j k i' j' k' i'' j'' : Fin (N + 1)}

/-- The identity operator keeps the edges of a degenerate simplex at the degenerate edge. -/
theorem levelMap_id_edgeOf (i j : Fin (N + 1)) :
    levelMap (𝟙 ⦋1⦌) (edgeOf W (pointSimplex N x) i j) = pointSimplex 1 x :=
  (levelMap_levelMap (Category.id_comp _) _).trans (edgeOf_pointSimplex x i j)

/-- A cell between edges of a degenerate simplex, as an endomorphism of the degenerate edge. -/
noncomputable def toPointEnd
    (α : hW.Cell (edgeOf W (pointSimplex N x) i j) (edgeOf W (pointSimplex N x) i' j')) :
    hW.PointEnd x :=
  hW.face (x := edgeOf W (pointSimplex N x) i j) (y := edgeOf W (pointSimplex N x) i' j')
    (𝟙 ⦋1⦌) (levelMap_id_edgeOf i j) (levelMap_id_edgeOf i' j') α

/-- The arrow of a cell between edges of a degenerate simplex is kept. -/
theorem arrow_toPointEnd
    (α : hW.Cell (edgeOf W (pointSimplex N x) i j) (edgeOf W (pointSimplex N x) i' j')) :
    HoPoint.arrow (hW.toPointEnd α) = HoPoint.arrow α := by
  rw [toPointEnd, arrow_face, op_id, CategoryTheory.Functor.map_id]
  exact HoPoint.map_id_arrow_eq _

/-- Composites go to composites. -/
theorem toPointEnd_comp
    (α : hW.Cell (edgeOf W (pointSimplex N x) i j) (edgeOf W (pointSimplex N x) i' j'))
    (β : hW.Cell (edgeOf W (pointSimplex N x) i' j') (edgeOf W (pointSimplex N x) i'' j'')) :
    hW.toPointEnd (α ≫ β) = hW.toPointEnd α ≫ hW.toPointEnd β :=
  hW.face_comp _ _ _ _ α β

/-- Identities go to the identity. -/
theorem toPointEnd_id : hW.toPointEnd (𝟙 (⟨edgeOf W (pointSimplex N x) i j⟩ :
    HoPoint (hW.segal 1))) = 𝟙 _ :=
  hW.face_id _ _

/-- Every endomorphism comes from cells between any two edges. -/
theorem exists_toPointEnd_eq (i j i' j' : Fin (N + 1)) (e : hW.PointEnd x) :
    ∃ α : hW.Cell (edgeOf W (pointSimplex N x) i j) (edgeOf W (pointSimplex N x) i' j'),
      hW.toPointEnd α = e := by
  refine ⟨hW.face (𝟙 ⦋1⦌) (by simp [levelMap, edgeOf_pointSimplex])
    (by simp [levelMap, edgeOf_pointSimplex]) e, HoPoint.arrow_injective ?_⟩
  rw [arrow_toPointEnd, arrow_face, op_id, CategoryTheory.Functor.map_id]
  exact HoPoint.map_id_arrow_eq _

variable {hij : i ≤ j} {hjk : j ≤ k} {hij' : i' ≤ j'} {hjk' : j' ≤ k'}
  {α : hW.Cell (edgeOf W (pointSimplex N x) i j) (edgeOf W (pointSimplex N x) i' j')}
  {β : hW.Cell (edgeOf W (pointSimplex N x) j k) (edgeOf W (pointSimplex N x) j' k')}

/-- Beside an identity on the left, horizontal composition keeps the endomorphism. -/
theorem toPointEnd_hcomp_left (h : hW.toPointEnd α = 𝟙 _) :
    hW.toPointEnd (hW.hcomp hij hjk hij' hjk' α β) = hW.toPointEnd β := by
  have e : ∀ a b c : Fin (N + 1), levelMap (SimplexCategory.σ (0 : Fin 2)) (pointSimplex 1 x) =
      triangleOf W (pointSimplex N x) a b c := fun a b c =>
    (levelMap_pointSimplex _ x).trans (levelMap_pointSimplex _ x).symm
  rw [hW.hcomp_eq_face (hW.face _ (e i j k) (e i' j' k') (hW.toPointEnd β))]
  · apply HoPoint.arrow_injective
    rw [arrow_toPointEnd, arrow_face, arrow_face, HoArrow.map_map, ← Functor.map_comp, ← op_comp,
      show SimplexCategory.δ (1 : Fin 3) ≫ SimplexCategory.σ (0 : Fin 2) = 𝟙 _ by
        ext q; fin_cases q <;> rfl, op_id, CategoryTheory.Functor.map_id,
      HoPoint.map_id_arrow_eq]
  · apply HoPoint.arrow_injective
    rw [arrow_face, arrow_face, HoArrow.map_map, ← Functor.map_comp, ← op_comp,
      show SimplexCategory.δ (2 : Fin 3) ≫ SimplexCategory.σ (0 : Fin 2) =
        SimplexCategory.σ (0 : Fin 1) ≫ SimplexCategory.δ (1 : Fin 2) by
        ext q; fin_cases q <;> rfl, op_comp, Functor.map_comp, ← HoArrow.map_map,
      ← hW.arrow_toPointEnd α, h]
    have hv : levelMap (SimplexCategory.δ (1 : Fin 2)) (pointSimplex 1 x) = pointSimplex 0 x :=
      levelMap_pointSimplex _ x
    rw [← hW.arrow_face _ hv hv, hW.cell_zero_eq (hW.face _ hv hv (hW.toPointEnd β)) (𝟙 _),
      ← hW.arrow_face (SimplexCategory.σ (0 : Fin 1)) (levelMap_pointSimplex _ x)
        (levelMap_pointSimplex _ x), hW.face_id]
  · apply HoPoint.arrow_injective
    rw [arrow_face, arrow_face, HoArrow.map_map, ← Functor.map_comp, ← op_comp,
      show SimplexCategory.δ (0 : Fin 3) ≫ SimplexCategory.σ (0 : Fin 2) = 𝟙 _ by
        ext q; fin_cases q <;> rfl, op_id, CategoryTheory.Functor.map_id,
      HoPoint.map_id_arrow_eq, arrow_toPointEnd]

/-- Beside an identity on the right, horizontal composition keeps the endomorphism. -/
theorem toPointEnd_hcomp_right (h : hW.toPointEnd β = 𝟙 _) :
    hW.toPointEnd (hW.hcomp hij hjk hij' hjk' α β) = hW.toPointEnd α := by
  have e : ∀ a b c : Fin (N + 1), levelMap (SimplexCategory.σ (1 : Fin 2)) (pointSimplex 1 x) =
      triangleOf W (pointSimplex N x) a b c := fun a b c =>
    (levelMap_pointSimplex _ x).trans (levelMap_pointSimplex _ x).symm
  rw [hW.hcomp_eq_face (hW.face _ (e i j k) (e i' j' k') (hW.toPointEnd α))]
  · apply HoPoint.arrow_injective
    rw [arrow_toPointEnd, arrow_face, arrow_face, HoArrow.map_map, ← Functor.map_comp, ← op_comp,
      show SimplexCategory.δ (1 : Fin 3) ≫ SimplexCategory.σ (1 : Fin 2) = 𝟙 _ by
        ext q; fin_cases q <;> rfl, op_id, CategoryTheory.Functor.map_id,
      HoPoint.map_id_arrow_eq]
  · apply HoPoint.arrow_injective
    rw [arrow_face, arrow_face, HoArrow.map_map, ← Functor.map_comp, ← op_comp,
      show SimplexCategory.δ (2 : Fin 3) ≫ SimplexCategory.σ (1 : Fin 2) = 𝟙 _ by
        ext q; fin_cases q <;> rfl, op_id, CategoryTheory.Functor.map_id,
      HoPoint.map_id_arrow_eq, arrow_toPointEnd]
  · apply HoPoint.arrow_injective
    rw [arrow_face, arrow_face, HoArrow.map_map, ← Functor.map_comp, ← op_comp,
      show SimplexCategory.δ (0 : Fin 3) ≫ SimplexCategory.σ (1 : Fin 2) =
        SimplexCategory.σ (0 : Fin 1) ≫ SimplexCategory.δ (0 : Fin 2) by
        ext q; fin_cases q <;> rfl, op_comp, Functor.map_comp, ← HoArrow.map_map,
      ← hW.arrow_toPointEnd β, h]
    have hv : levelMap (SimplexCategory.δ (0 : Fin 2)) (pointSimplex 1 x) = pointSimplex 0 x :=
      levelMap_pointSimplex _ x
    rw [← hW.arrow_face _ hv hv, hW.cell_zero_eq (hW.face _ hv hv (hW.toPointEnd α)) (𝟙 _),
      ← hW.arrow_face (SimplexCategory.σ (0 : Fin 1)) (levelMap_pointSimplex _ x)
        (levelMap_pointSimplex _ x), hW.face_id]

/-- Horizontal composition of endomorphisms of a degenerate edge is composition. -/
theorem toPointEnd_hcomp :
    hW.toPointEnd (hW.hcomp hij hjk hij' hjk' α β) = hW.toPointEnd α ≫ hW.toPointEnd β := by
  obtain ⟨u, hu⟩ := hW.exists_toPointEnd_eq (x := x) j k j k (𝟙 _)
  obtain ⟨v, hv⟩ := hW.exists_toPointEnd_eq (x := x) i' j' i' j' (𝟙 _)
  have hu' : u = 𝟙 _ := HoPoint.arrow_injective (by
    rw [← hW.arrow_toPointEnd u, hu, ← hW.arrow_toPointEnd (𝟙 _), toPointEnd_id])
  have hv' : v = 𝟙 _ := HoPoint.arrow_injective (by
    rw [← hW.arrow_toPointEnd v, hv, ← hW.arrow_toPointEnd (𝟙 _), toPointEnd_id])
  obtain ⟨β₁, hβ₁⟩ := hW.exists_toPointEnd_eq (x := x) j k j' k' (𝟙 _)
  obtain ⟨β₂, hβ₂⟩ := hW.exists_toPointEnd_eq (x := x) j' k' j' k' (hW.toPointEnd β)
  have e : hW.hcomp hij hjk hij' hjk' α β =
      hW.hcomp hij hjk hij' hjk' α β₁ ≫ hW.hcomp hij' hjk' hij' hjk' v β₂ := by
    rw [hW.hcomp_comp, hv', Category.comp_id]
    congr 1
    apply HoPoint.arrow_injective
    rw [← hW.arrow_toPointEnd, ← hW.arrow_toPointEnd, toPointEnd_comp, hβ₁, hβ₂,
      Category.id_comp]
  rw [e, toPointEnd_comp, hW.toPointEnd_hcomp_right hβ₁, hW.toPointEnd_hcomp_left hv, hβ₂]

/-- The endomorphisms of the degenerate edge on a point commute. -/
theorem pointEnd_comm (e e' : hW.PointEnd x) : e ≫ e' = e' ≫ e := by
  obtain ⟨α, hα⟩ := hW.exists_toPointEnd_eq (x := x) (0 : Fin 3) 1 0 1 e
  obtain ⟨β, hβ⟩ := hW.exists_toPointEnd_eq (x := x) (1 : Fin 3) 2 1 2 e'
  have h := hW.hcomp_comp (ω := pointSimplex 2 x) (i := 0) (j := 1) (k := 2) (i' := 0) (j' := 1)
    (k' := 2) (i'' := 0) (j'' := 1) (k'' := 2) (hij := by decide) (hjk := by decide)
    (hij' := by decide) (hjk' := by decide) (hij'' := by decide) (hjk'' := by decide)
    (α := 𝟙 _) (β := β) (α' := α) (β' := 𝟙 _)
  rw [Category.id_comp, Category.comp_id] at h
  have h' := congrArg hW.toPointEnd h
  rw [toPointEnd_comp, hW.toPointEnd_hcomp, hW.toPointEnd_hcomp, hW.toPointEnd_hcomp,
    toPointEnd_id, toPointEnd_id, Category.id_comp, Category.comp_id, hα, hβ] at h'
  exact h'.symm

end Point

end IsPinned

end HigherCat.Bridge
