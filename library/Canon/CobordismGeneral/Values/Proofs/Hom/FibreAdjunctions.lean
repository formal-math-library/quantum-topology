import Canon.Bridge.Proofs.HigherCat.PointedMorita.Base.UnitIso
import Canon.CobordismGeneral.Values.Proofs.Hom.PointFibre

/-!
# Adjunctions in homotopy fibres over a point

Let the fibre be taken over a point in a complete row of edges.  A counit in the total space for a
unit of the fibre gives one in the fibre.  An edge of the fibre whose image is one side of an
adjunction is that side of one in the fibre: the other side moves into the fibre along an
invertible cell, and a second such move, over the inverse of the image of the unit, makes that
image the identity.

## Main results

* `CobordismGeneral.Values.IsPointFibre.exists_counit`
* `CobordismGeneral.Values.IsPointFibre.exists_rightAdjoint`, `exists_leftAdjoint`
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge

namespace CobordismGeneral.Values

section Image

variable {W W' : SimplicialObject (SimplicialObject SSet.{u})} (hW : IsPinned W)
  (hW' : IsPinned W') (φ : W ⟶ W') {N : ℕ} {ω ω' : levelPoint W N} {x : levelPoint W' 0}
  (hω : mapPoint φ ω = pointSimplex N x) (hω' : mapPoint φ ω' = pointSimplex N x)
  (Θ : hW.Cell ω ω')

/-- The image of the cell between two edges of simplices over a degenerate simplex. -/
theorem mapCell_edgeCell (i j : Fin (N + 1)) :
    hW.mapCell hW' φ (IsPinned.mapPoint_edgeOf_point φ hω i j)
        (IsPinned.mapPoint_edgeOf_point φ hω' i j) (hW.edgeCell Θ i j) =
      hW'.toPointEnd (hW'.edgeCell (hW.mapCell hW' φ hω hω' Θ) i j) := by
  apply HoPoint.arrow_injective
  rw [IsPinned.arrow_mapCell, IsPinned.arrow_toPointEnd, IsPinned.edgeCell, IsPinned.edgeCell,
    IsPinned.arrow_face, IsPinned.arrow_face, IsPinned.arrow_mapCell, HoArrow.map_map,
    HoArrow.map_map, φ.naturality]

/-- Over a degenerate simplex a cell between simplices is the identity on degenerate edges. -/
theorem mapCell_edgeCell_self (i : Fin (N + 1)) :
    hW.mapCell hW' φ (IsPinned.mapPoint_edgeOf_point φ hω i i)
        (IsPinned.mapPoint_edgeOf_point φ hω' i i) (hW.edgeCell Θ i i) = 𝟙 _ := by
  rw [mapCell_edgeCell hW hW' φ hω hω', hW'.edgeCell_self, hW'.toPointEnd_id]

/-- Over a degenerate simplex the long edge of a cell between simplices is the composite of the
short edges. -/
theorem mapCell_edgeCell_comp {i j k : Fin (N + 1)} (hij : i ≤ j) (hjk : j ≤ k) :
    hW.mapCell hW' φ (IsPinned.mapPoint_edgeOf_point φ hω i k)
        (IsPinned.mapPoint_edgeOf_point φ hω' i k) (hW.edgeCell Θ i k) =
      hW.mapCell hW' φ (IsPinned.mapPoint_edgeOf_point φ hω i j)
          (IsPinned.mapPoint_edgeOf_point φ hω' i j) (hW.edgeCell Θ i j) ≫
        hW.mapCell hW' φ (IsPinned.mapPoint_edgeOf_point φ hω j k)
          (IsPinned.mapPoint_edgeOf_point φ hω' j k) (hW.edgeCell Θ j k) := by
  rw [mapCell_edgeCell hW hW' φ hω hω', mapCell_edgeCell hW hW' φ hω hω',
    mapCell_edgeCell hW hW' φ hω hω', hW'.edgeCell_eq_hcomp _ hij hjk, hW'.toPointEnd_hcomp]

end Image

namespace IsPointFibre

variable {SP SQ SA : Type u} {P Q A : SimplicialObject (SimplicialObject SSet.{u})}
  {j : P ⟶ Q} {p : Q ⟶ A} {x : levelPoint A 0} {σP : P _⦋0⦌ ⟶ discreteSpace SP}
  {σQ : Q _⦋0⦌ ⟶ discreteSpace SQ} {σA : A _⦋0⦌ ⟶ discreteSpace SA}
  (h : IsPointFibre j p x σP σQ σA)

include h

/-- Images of cells of the fibre are identities of the base, with the end named. -/
theorem mapCell_image {d d' : levelPoint P 1} {G G' : levelPoint Q 1} (hd : mapPoint j d = G)
    (hd' : mapPoint j d' = G') (hG : mapPoint p G = pointSimplex 1 x)
    (hG' : mapPoint p G' = pointSimplex 1 x) (g : h.markedP.isPinned.Cell d d') :
    h.markedQ.isPinned.mapCell h.markedA.isPinned p hG hG'
      (h.markedP.isPinned.mapCell h.markedQ.isPinned j hd hd' g) = 𝟙 _ := by
  subst hd hd'
  exact h.mapCell_mapCell g

variable {ωP : levelPoint P 4}
  {a : h.markedP.isPinned.Cell (edgeOf P ωP 1 2) (edgeOf P ωP 3 4)}
  {b : h.markedP.isPinned.Cell (edgeOf P ωP 0 1) (edgeOf P ωP 2 3)} [IsIso a] [IsIso b]
  [IsIso (h.markedP.isPinned.mapEdge h.markedQ.isPinned j a)]
  [IsIso (h.markedP.isPinned.mapEdge h.markedQ.isPinned j b)]

omit [IsIso a] [IsIso b] [IsIso (h.markedP.isPinned.mapEdge h.markedQ.isPinned j a)]
  [IsIso (h.markedP.isPinned.mapEdge h.markedQ.isPinned j b)] in
/-- The images of a unit and a counit over a simplex of the fibre with the right triangle identity
are inverse endomorphisms of the degenerate edge. -/
theorem imageEnd_unit_comp_counit
    {η : h.markedQ.isPinned.Cell (edgeOf Q (mapPoint j ωP) 1 1) (edgeOf Q (mapPoint j ωP) 1 3)}
    {ε : h.markedQ.isPinned.Cell (edgeOf Q (mapPoint j ωP) 0 2) (edgeOf Q (mapPoint j ωP) 2 2)}
    (hr : h.markedQ.isPinned.rightZigzag η ε =
      h.markedP.isPinned.mapEdge h.markedQ.isPinned j b) :
    h.markedQ.isPinned.imageEnd h.markedA.isPinned p (h.mapPoint_base ωP) η ≫
      h.markedQ.isPinned.imageEnd h.markedA.isPinned p (h.mapPoint_base ωP) ε = 𝟙 _ := by
  have hA := h.markedA.isPinned
  have hQ := h.markedQ.isPinned
  have e := congrArg (hQ.imageEnd hA p (h.mapPoint_base ωP)) hr
  rw [IsPinned.rightZigzag, hQ.imageEnd_comp hA p, hQ.imageEnd_hcomp hA p,
    hQ.imageEnd_hcomp hA p, hQ.imageEnd_id hA p, hQ.imageEnd_id hA p, Category.id_comp,
    Category.comp_id] at e
  exact e.trans (h.imageEnd_mapEdge b)

/-- A unit and a counit of the fibre whose images have the triangle identities have invertible
zigzags. -/
theorem isIso_zigzag {η : h.markedP.isPinned.Cell (edgeOf P ωP 1 1) (edgeOf P ωP 1 3)}
    {ε : h.markedP.isPinned.Cell (edgeOf P ωP 0 2) (edgeOf P ωP 2 2)}
    (hd : h.markedQ.isPinned.IsTriangleData (h.markedP.isPinned.mapEdge h.markedQ.isPinned j a)
      (h.markedP.isPinned.mapEdge h.markedQ.isPinned j b)
      (h.markedP.isPinned.mapEdge h.markedQ.isPinned j η)
      (h.markedP.isPinned.mapEdge h.markedQ.isPinned j ε)) :
    IsIso (h.markedP.isPinned.leftZigzag a b η ε) ∧
      IsIso (h.markedP.isPinned.rightZigzag η ε) := by
  have hP := h.markedP.isPinned
  have hQ := h.markedQ.isPinned
  refine ⟨h.isIso_of_isIso_mapEdge _ ?_, h.isIso_of_isIso_mapEdge _ ?_⟩
  · rw [hP.mapCell_leftZigzag hQ j, show hQ.leftZigzag (hP.mapEdge hQ j a) (hP.mapEdge hQ j b) _ _
      = inv (hP.mapEdge hQ j a) from IsIso.eq_inv_of_hom_inv_id hd.left]
    infer_instance
  · rw [hP.mapCell_rightZigzag hQ j, hd.right]
    infer_instance

/-- A unit of the fibre with a counit in the total space has one in the fibre. -/
theorem exists_counit {η : h.markedP.isPinned.Cell (edgeOf P ωP 1 1) (edgeOf P ωP 1 3)}
    {ε : h.markedQ.isPinned.Cell (edgeOf Q (mapPoint j ωP) 0 2) (edgeOf Q (mapPoint j ωP) 2 2)}
    (hd : h.markedQ.isPinned.IsTriangleData (h.markedP.isPinned.mapEdge h.markedQ.isPinned j a)
      (h.markedP.isPinned.mapEdge h.markedQ.isPinned j b)
      (h.markedP.isPinned.mapEdge h.markedQ.isPinned j η) ε) :
    ∃ εP : h.markedP.isPinned.Cell (edgeOf P ωP 0 2) (edgeOf P ωP 2 2),
      h.markedP.isPinned.IsTriangleData a b η εP := by
  have hP := h.markedP.isPinned
  have e := h.imageEnd_unit_comp_counit hd.right
  rw [h.imageEnd_mapEdge, Category.id_comp] at e
  obtain ⟨ε₀, rfl⟩ := h.exists_lift_edge ε e
  obtain ⟨hl, hr⟩ := h.isIso_zigzag hd
  have : IsIso (hP.leftZigzag a b η ε₀) := hl
  exact hP.exists_isTriangleData a b η ε₀ inferInstance hr

omit [IsIso a] [IsIso b]
  [IsIso (h.markedP.isPinned.mapEdge h.markedQ.isPinned j a)]
  [IsIso (h.markedP.isPinned.mapEdge h.markedQ.isPinned j b)]

/-- Adjunction data of the total space on sides isomorphic to edges of the fibre, carried to the
image of a simplex of the fibre. -/
theorem exists_carried {ω : levelPoint Q 4}
    {a : h.markedQ.isPinned.Cell (edgeOf Q ω 1 2) (edgeOf Q ω 3 4)}
    {b : h.markedQ.isPinned.Cell (edgeOf Q ω 0 1) (edgeOf Q ω 2 3)} [IsIso a] [IsIso b]
    {η : h.markedQ.isPinned.Cell (edgeOf Q ω 1 1) (edgeOf Q ω 1 3)}
    {ε : h.markedQ.isPinned.Cell (edgeOf Q ω 0 2) (edgeOf Q ω 2 2)}
    (hd : h.markedQ.isPinned.IsTriangleData a b η ε) (c d : levelPoint P 1)
    (θ₁ : h.markedQ.isPinned.Cell (edgeOf Q ω 1 2) (mapPoint j c)) [IsIso θ₁]
    (θ₂ : h.markedQ.isPinned.Cell (edgeOf Q ω 2 3) (mapPoint j d)) [IsIso θ₂] :
    ∃ (ωP : levelPoint P 4)
      (α : h.markedP.isPinned.Cell (edgeOf P ωP 1 2) (edgeOf P ωP 3 4))
      (β : h.markedP.isPinned.Cell (edgeOf P ωP 0 1) (edgeOf P ωP 2 3))
      (_ : IsIso α) (_ : IsIso β)
      (_ : IsIso (h.markedP.isPinned.mapEdge h.markedQ.isPinned j α))
      (_ : IsIso (h.markedP.isPinned.mapEdge h.markedQ.isPinned j β))
      (g₁ : h.markedP.isPinned.Cell c (edgeOf P ωP 1 2))
      (g₂ : h.markedP.isPinned.Cell d (edgeOf P ωP 2 3))
      (Θ : h.markedQ.isPinned.Cell ω (mapPoint j ωP)) (_ : IsIso Θ),
      SSet.π₀.mk (edgeOf P ωP 1 2) = SSet.π₀.mk c ∧
      SSet.π₀.mk (edgeOf P ωP 2 3) = SSet.π₀.mk d ∧
      h.markedQ.isPinned.edgeCell Θ 1 2 = θ₁ ≫ h.markedP.isPinned.mapCell h.markedQ.isPinned j rfl
        (IsPinned.mapPoint_edgeOf j ωP 1 2) g₁ ∧
      h.markedQ.isPinned.edgeCell Θ 2 3 = θ₂ ≫ h.markedP.isPinned.mapCell h.markedQ.isPinned j rfl
        (IsPinned.mapPoint_edgeOf j ωP 2 3) g₂ ∧
      h.markedQ.isPinned.IsTriangleData (h.markedP.isPinned.mapEdge h.markedQ.isPinned j α)
        (h.markedP.isPinned.mapEdge h.markedQ.isPinned j β)
        (inv (h.markedQ.isPinned.edgeCell Θ 1 1) ≫ η ≫ h.markedQ.isPinned.edgeCell Θ 1 3)
        (inv (h.markedQ.isPinned.edgeCell Θ 0 2) ≫ ε ≫ h.markedQ.isPinned.edgeCell Θ 2 2) := by
  have hP := h.markedP.isPinned
  have hQ := h.markedQ.isPinned
  -- the marks of the two sides agree
  have start₁ : SSet.π₀.mk (levelMap (SimplexCategory.const ⦋0⦌ ⦋4⦌ (1 : Fin 5)) ω) =
      SSet.π₀.mk (mapPoint j (startOf c)) :=
    h.markedQ.π₀_eq_of_cell (hQ.face _ (IsPinned.levelMap_edge_vertex ω (by decide)).1
      (levelMap_mapPoint j _ c) θ₁)
  have end₁ : SSet.π₀.mk (levelMap (SimplexCategory.const ⦋0⦌ ⦋4⦌ (2 : Fin 5)) ω) =
      SSet.π₀.mk (mapPoint j (endOf c)) :=
    h.markedQ.π₀_eq_of_cell (hQ.face _ (IsPinned.levelMap_edge_vertex ω (by decide)).2
      (levelMap_mapPoint j _ c) θ₁)
  have start₂ : SSet.π₀.mk (levelMap (SimplexCategory.const ⦋0⦌ ⦋4⦌ (2 : Fin 5)) ω) =
      SSet.π₀.mk (mapPoint j (startOf d)) :=
    h.markedQ.π₀_eq_of_cell (hQ.face _ (IsPinned.levelMap_edge_vertex ω (by decide)).1
      (levelMap_mapPoint j _ d) θ₂)
  have end₂ : SSet.π₀.mk (levelMap (SimplexCategory.const ⦋0⦌ ⦋4⦌ (3 : Fin 5)) ω) =
      SSet.π₀.mk (mapPoint j (endOf d)) :=
    h.markedQ.π₀_eq_of_cell (hQ.face _ (IsPinned.levelMap_edge_vertex ω (by decide)).2
      (levelMap_mapPoint j _ d) θ₂)
  have h₁₃ : SSet.π₀.mk (levelMap (SimplexCategory.const ⦋0⦌ ⦋4⦌ (1 : Fin 5)) ω) =
      SSet.π₀.mk (levelMap (SimplexCategory.const ⦋0⦌ ⦋4⦌ (3 : Fin 5)) ω) :=
    h.markedQ.π₀_eq_of_cell (hQ.startCell (by decide) (by decide) a)
  have md : markOf σP (endOf d) = markOf σP (startOf c) :=
    IsMarked.mark_eq_of_π₀_eq σP
      (h.π₀_eq_of_map_eq (end₂.symm.trans (h₁₃.symm.trans start₁)))
  have mc : markOf σP (endOf c) = markOf σP (startOf d) :=
    IsMarked.mark_eq_of_π₀_eq σP (h.π₀_eq_of_map_eq (end₁.symm.trans start₂))
  obtain ⟨ωP, e₀, e₁, e₂, e₃⟩ := h.markedP.exists_four d c d c md mc md
  -- the identifications of the copies in the fibre
  have iso : ∀ {s t : levelPoint P 1}, SSet.π₀.mk s = SSet.π₀.mk t →
      ∃ g : hP.Cell s t, IsIso g := fun e => by
    obtain ⟨u⟩ := HoPoint.nonempty_iso_of_π₀_eq (hZ := hP.segal 1) (p := ⟨_⟩) (q := ⟨_⟩) e
    exact ⟨u.hom, u.isIso_hom⟩
  obtain ⟨α, hα⟩ := iso (e₁.trans e₃.symm)
  obtain ⟨β, hβ⟩ := iso (e₀.trans e₂.symm)
  obtain ⟨g₁, hg₁⟩ := iso e₁.symm
  obtain ⟨g₂, hg₂⟩ := iso e₂.symm
  let a' := hP.mapEdge hQ j α
  let b' := hP.mapEdge hQ j β
  have : IsIso a' := hP.isIso_mapCell hQ j α
  have : IsIso b' := hP.isIso_mapCell hQ j β
  let θ₁' := θ₁ ≫ hP.mapCell hQ j rfl (IsPinned.mapPoint_edgeOf j ωP 1 2) g₁
  let θ₂' := θ₂ ≫ hP.mapCell hQ j rfl (IsPinned.mapPoint_edgeOf j ωP 2 3) g₂
  have := hP.isIso_mapCell hQ j (hx := rfl) (hy := IsPinned.mapPoint_edgeOf j ωP 1 2) g₁
  have := hP.isIso_mapCell hQ j (hx := rfl) (hy := IsPinned.mapPoint_edgeOf j ωP 2 3) g₂
  obtain ⟨Θ, hΘ, t₀, t₁, t₂, t₃⟩ := h.markedQ.exists_transport
    (ω := ω) (ω' := mapPoint j ωP) (b ≫ θ₂' ≫ inv b') θ₁' θ₂' (inv a ≫ θ₁' ≫ a')
  refine ⟨ωP, α, β, hα, hβ, ‹IsIso a'›, ‹IsIso b'›, g₁, g₂, Θ, hΘ, e₁, e₂, t₁, t₂, ?_⟩
  exact IsPinned.IsTriangleData.transport hQ hd (Θ := Θ) (a' := a') (b' := b')
    (by rw [t₁, t₃, IsIso.hom_inv_id_assoc]) (by rw [t₀, t₂]; simp) (by simp) (by simp)

/-- **Correction.**  Adjunction data over a simplex of the fibre, carried along cells to edges of
the fibre whose images cancel that of the unit, give adjunction data of the fibre. -/
theorem exists_corrected {ω : levelPoint P 4}
    {a : h.markedQ.isPinned.Cell (edgeOf Q (mapPoint j ω) 1 2) (edgeOf Q (mapPoint j ω) 3 4)}
    {b : h.markedQ.isPinned.Cell (edgeOf Q (mapPoint j ω) 0 1) (edgeOf Q (mapPoint j ω) 2 3)}
    [IsIso a] [IsIso b]
    {η : h.markedQ.isPinned.Cell (edgeOf Q (mapPoint j ω) 1 1) (edgeOf Q (mapPoint j ω) 1 3)}
    {ε : h.markedQ.isPinned.Cell (edgeOf Q (mapPoint j ω) 0 2) (edgeOf Q (mapPoint j ω) 2 2)}
    (hd : h.markedQ.isPinned.IsTriangleData a b η ε) (c d : levelPoint P 1)
    (θ₁ : h.markedQ.isPinned.Cell (edgeOf Q (mapPoint j ω) 1 2) (mapPoint j c)) [IsIso θ₁]
    (θ₂ : h.markedQ.isPinned.Cell (edgeOf Q (mapPoint j ω) 2 3) (mapPoint j d)) [IsIso θ₂]
    (e : h.markedQ.isPinned.imageEnd h.markedA.isPinned p (h.mapPoint_base ω) η ≫
      h.markedQ.isPinned.mapCell h.markedA.isPinned p
          (IsPinned.mapPoint_edgeOf_point p (h.mapPoint_base ω) 1 2) (h.mapPoint_base c) θ₁ ≫
        h.markedQ.isPinned.mapCell h.markedA.isPinned p
          (IsPinned.mapPoint_edgeOf_point p (h.mapPoint_base ω) 2 3) (h.mapPoint_base d) θ₂ =
      𝟙 _) :
    ∃ (ωP : levelPoint P 4)
      (aP : h.markedP.isPinned.Cell (edgeOf P ωP 1 2) (edgeOf P ωP 3 4))
      (bP : h.markedP.isPinned.Cell (edgeOf P ωP 0 1) (edgeOf P ωP 2 3))
      (_ : IsIso aP) (_ : IsIso bP)
      (ηP : h.markedP.isPinned.Cell (edgeOf P ωP 1 1) (edgeOf P ωP 1 3))
      (εP : h.markedP.isPinned.Cell (edgeOf P ωP 0 2) (edgeOf P ωP 2 2)),
      h.markedP.isPinned.IsTriangleData aP bP ηP εP ∧
      SSet.π₀.mk (edgeOf P ωP 1 2) = SSet.π₀.mk c ∧
      SSet.π₀.mk (edgeOf P ωP 2 3) = SSet.π₀.mk d := by
  have hP := h.markedP.isPinned
  have hQ := h.markedQ.isPinned
  have hA := h.markedA.isPinned
  obtain ⟨ω', α, β, _, _, _, _, g₁, g₂, Φ, _, e₁, e₂, t₁, t₂, hd'⟩ :=
    h.exists_carried hd c d θ₁ θ₂
  have hz := h.mapPoint_base ω
  have hz' := h.mapPoint_base ω'
  have hη : hQ.imageEnd hA p hz' (inv (hQ.edgeCell Φ 1 1) ≫ η ≫ hQ.edgeCell Φ 1 3) = 𝟙 _ := by
    have i₀ : hQ.mapCell hA p (IsPinned.mapPoint_edgeOf_point p hz' 1 1)
        (IsPinned.mapPoint_edgeOf_point p hz 1 1) (inv (hQ.edgeCell Φ 1 1)) = 𝟙 _ := by
      have e := hQ.mapCell_comp hA p (hx := IsPinned.mapPoint_edgeOf_point p hz' 1 1)
        (hy := IsPinned.mapPoint_edgeOf_point p hz 1 1)
        (hz := IsPinned.mapPoint_edgeOf_point p hz' 1 1) (inv (hQ.edgeCell Φ 1 1))
        (hQ.edgeCell Φ 1 1)
      rw [IsIso.inv_hom_id, mapCell_edgeCell_self hQ hA p hz hz', Category.comp_id,
        hQ.mapCell_id hA p] at e
      exact e.symm
    refine (hQ.mapCell_comp hA p (hy := IsPinned.mapPoint_edgeOf_point p hz 1 1) _ _).trans ?_
    rw [i₀, Category.id_comp,
      hQ.mapCell_comp hA p (hy := IsPinned.mapPoint_edgeOf_point p hz 1 3),
      mapCell_edgeCell_comp hQ hA p hz hz' Φ (j := (2 : Fin 5)) (by decide) (by decide), t₁, t₂,
      hQ.mapCell_comp hA p (hy := h.mapPoint_base c), h.mapCell_image, Category.comp_id,
      hQ.mapCell_comp hA p (hy := h.mapPoint_base d), h.mapCell_image, Category.comp_id]
    exact e
  generalize inv (hQ.edgeCell Φ 1 1) ≫ η ≫ hQ.edgeCell Φ 1 3 = η' at hd' hη
  obtain ⟨ηP, rfl⟩ := h.exists_lift_edge η' hη
  obtain ⟨εP, hεP⟩ := h.exists_counit hd'
  exact ⟨ω', α, β, ‹_›, ‹_›, ηP, εP, hεP, e₁, e₂⟩

/-- **Right adjoints in the fibre.**  An edge of the fibre whose image is the left side of
adjunction data has a right adjoint in the fibre. -/
theorem exists_rightAdjoint {ω : levelPoint Q 4}
    {a : h.markedQ.isPinned.Cell (edgeOf Q ω 1 2) (edgeOf Q ω 3 4)}
    {b : h.markedQ.isPinned.Cell (edgeOf Q ω 0 1) (edgeOf Q ω 2 3)} [IsIso a] [IsIso b]
    {η : h.markedQ.isPinned.Cell (edgeOf Q ω 1 1) (edgeOf Q ω 1 3)}
    {ε : h.markedQ.isPinned.Cell (edgeOf Q ω 0 2) (edgeOf Q ω 2 2)}
    (hd : h.markedQ.isPinned.IsTriangleData a b η ε) (c : levelPoint P 1)
    (hc : SSet.π₀.mk (edgeOf Q ω 1 2) = SSet.π₀.mk (mapPoint j c)) :
    ∃ (ωP : levelPoint P 4)
      (aP : h.markedP.isPinned.Cell (edgeOf P ωP 1 2) (edgeOf P ωP 3 4))
      (bP : h.markedP.isPinned.Cell (edgeOf P ωP 0 1) (edgeOf P ωP 2 3))
      (_ : IsIso aP) (_ : IsIso bP)
      (ηP : h.markedP.isPinned.Cell (edgeOf P ωP 1 1) (edgeOf P ωP 1 3))
      (εP : h.markedP.isPinned.Cell (edgeOf P ωP 0 2) (edgeOf P ωP 2 2)),
      h.markedP.isPinned.IsTriangleData aP bP ηP εP ∧
      SSet.π₀.mk (edgeOf P ωP 1 2) = SSet.π₀.mk c := by
  have hQ := h.markedQ.isPinned
  have hA := h.markedA.isPinned
  let y := mapPoint p ω
  have hp : SSet.π₀.mk (edgeOf A y 1 2) = SSet.π₀.mk (pointSimplex 1 x) := by
    rw [← IsPinned.mapPoint_edgeOf]
    exact (π₀_mapPoint_eq p hc).trans (congrArg SSet.π₀.mk (h.mapPoint_base c))
  have y₁ : SSet.π₀.mk (edgeOf A y 1 1) = SSet.π₀.mk (pointSimplex 1 x) := by
    rw [edgeOf_self]
    refine IsMarked.π₀_levelMap_eq _ ?_
    rw [← (IsPinned.levelMap_edge_vertex y (i := 1) (j := 2) (by decide)).1]
    exact (IsMarked.π₀_levelMap_eq _ hp).trans
      (congrArg SSet.π₀.mk ((levelMap_pointSimplex _ x).trans (levelMap_zero x _)))
  have y₂ : SSet.π₀.mk (edgeOf A y 2 2) = SSet.π₀.mk (pointSimplex 1 x) := by
    rw [edgeOf_self]
    refine IsMarked.π₀_levelMap_eq _ ?_
    rw [← (IsPinned.levelMap_edge_vertex y (i := 1) (j := 2) (by decide)).2]
    exact (IsMarked.π₀_levelMap_eq _ hp).trans
      (congrArg SSet.π₀.mk ((levelMap_pointSimplex _ x).trans (levelMap_zero x _)))
  obtain ⟨κ⟩ := HoPoint.nonempty_iso_of_π₀_eq (hZ := hA.segal 1) (p := ⟨edgeOf A y 1 2⟩)
    (q := ⟨edgeOf A y 2 2⟩) (hp.trans y₂.symm)
  let κ₁ : hA.Cell (edgeOf A y 1 2) (edgeOf A y 2 2) := κ.hom
  have : IsIso κ₁ := κ.isIso_hom
  have : IsIso (hQ.mapEdge hA p a) := hQ.isIso_mapCell hA p a
  have : IsIso (hQ.mapEdge hA p b) := hQ.isIso_mapCell hA p b
  obtain ⟨X, hX⟩ := IsPinned.IsTriangleData.exists_iso_right hA
    (IsPinned.IsTriangleData.map hQ hA p hd) κ₁
  obtain ⟨u⟩ := HoPoint.nonempty_iso_of_π₀_eq (hZ := hA.segal 1) (p := ⟨edgeOf A y 1 1⟩)
    (q := ⟨pointSimplex 1 x⟩) y₁
  let ψ : hA.Cell (edgeOf A y 2 3) (pointSimplex 1 x) := inv X ≫ u.hom
  have : IsIso ψ := IsIso.comp_isIso
  obtain ⟨d, θ₂, _, -⟩ := h.exists_edge_of_iso (edgeOf Q ω 2 3)
    (IsPinned.mapPoint_edgeOf p ω 2 3) ψ
  obtain ⟨θ⟩ := HoPoint.nonempty_iso_of_π₀_eq (hZ := hQ.segal 1) (p := ⟨edgeOf Q ω 1 2⟩)
    (q := ⟨mapPoint j c⟩) hc
  let θ₁ : hQ.Cell (edgeOf Q ω 1 2) (mapPoint j c) := θ.hom
  have : IsIso θ₁ := θ.isIso_hom
  have hP := h.markedP.isPinned
  obtain ⟨ω₁, α, β, _, _, _, _, -, -, Θ, _, e₁, -, -, -, h₁⟩ := h.exists_carried hd c d θ₁ θ₂
  generalize inv (hQ.edgeCell Θ 1 1) ≫ η ≫ hQ.edgeCell Θ 1 3 = η₁ at h₁
  generalize inv (hQ.edgeCell Θ 0 2) ≫ ε ≫ hQ.edgeCell Θ 2 2 = ε₁ at h₁
  have hz := h.mapPoint_base ω₁
  have he := h.imageEnd_unit_comp_counit h₁.right
  have : IsIso (hQ.imageEnd hA p hz η₁) := ⟨_, he, (hA.pointEnd_comm _ _).trans he⟩
  -- the right side moves over the inverse of the image of the unit
  obtain ⟨d', K, _, hK⟩ := h.exists_edge_of_iso (edgeOf Q (mapPoint j ω₁) 2 3)
    (IsPinned.mapPoint_edgeOf_point p hz 2 3) (inv (hQ.imageEnd hA p hz η₁))
  let τ := hP.mapCell hQ j (IsPinned.mapPoint_edgeOf j ω₁ 1 2) rfl (𝟙 _)
  have : IsIso τ := hP.isIso_mapCell hQ j _
  obtain ⟨ωP, aP, bP, hα, hβ, ηP, εP, hd', e₁', -⟩ :=
    h.exists_corrected h₁ (edgeOf P ω₁ 1 2) d' τ K (by
      rw [h.mapCell_image, hK, Category.id_comp]
      exact IsIso.hom_inv_id (hQ.imageEnd hA p hz η₁))
  exact ⟨ωP, aP, bP, hα, hβ, ηP, εP, hd', e₁'.trans e₁⟩

/-- **Left adjoints in the fibre.**  An edge of the fibre whose image is the right side of
adjunction data has a left adjoint in the fibre. -/
theorem exists_leftAdjoint {ω : levelPoint Q 4}
    {a : h.markedQ.isPinned.Cell (edgeOf Q ω 1 2) (edgeOf Q ω 3 4)}
    {b : h.markedQ.isPinned.Cell (edgeOf Q ω 0 1) (edgeOf Q ω 2 3)} [IsIso a] [IsIso b]
    {η : h.markedQ.isPinned.Cell (edgeOf Q ω 1 1) (edgeOf Q ω 1 3)}
    {ε : h.markedQ.isPinned.Cell (edgeOf Q ω 0 2) (edgeOf Q ω 2 2)}
    (hd : h.markedQ.isPinned.IsTriangleData a b η ε) (c : levelPoint P 1)
    (hc : SSet.π₀.mk (edgeOf Q ω 2 3) = SSet.π₀.mk (mapPoint j c)) :
    ∃ (ωP : levelPoint P 4)
      (aP : h.markedP.isPinned.Cell (edgeOf P ωP 1 2) (edgeOf P ωP 3 4))
      (bP : h.markedP.isPinned.Cell (edgeOf P ωP 0 1) (edgeOf P ωP 2 3))
      (_ : IsIso aP) (_ : IsIso bP)
      (ηP : h.markedP.isPinned.Cell (edgeOf P ωP 1 1) (edgeOf P ωP 1 3))
      (εP : h.markedP.isPinned.Cell (edgeOf P ωP 0 2) (edgeOf P ωP 2 2)),
      h.markedP.isPinned.IsTriangleData aP bP ηP εP ∧
      SSet.π₀.mk (edgeOf P ωP 2 3) = SSet.π₀.mk c := by
  have hP := h.markedP.isPinned
  have hQ := h.markedQ.isPinned
  have hA := h.markedA.isPinned
  let y := mapPoint p ω
  have hp : SSet.π₀.mk (edgeOf A y 2 3) = SSet.π₀.mk (pointSimplex 1 x) := by
    rw [← IsPinned.mapPoint_edgeOf]
    exact (π₀_mapPoint_eq p hc).trans (congrArg SSet.π₀.mk (h.mapPoint_base c))
  have y₂ : SSet.π₀.mk (edgeOf A y 2 2) = SSet.π₀.mk (pointSimplex 1 x) := by
    rw [edgeOf_self]
    refine IsMarked.π₀_levelMap_eq _ ?_
    rw [← (IsPinned.levelMap_edge_vertex y (i := 2) (j := 3) (by decide)).1]
    exact (IsMarked.π₀_levelMap_eq _ hp).trans
      (congrArg SSet.π₀.mk ((levelMap_pointSimplex _ x).trans (levelMap_zero x _)))
  have y₁ : SSet.π₀.mk (edgeOf A y 1 1) = SSet.π₀.mk (pointSimplex 1 x) := by
    rw [edgeOf_self]
    refine IsMarked.π₀_levelMap_eq _ ?_
    refine (h.markedA.π₀_eq_of_cell
      (hA.startCell (by decide) (by decide) (hQ.mapEdge hA p a))).trans ?_
    rw [← (IsPinned.levelMap_edge_vertex y (i := 2) (j := 3) (by decide)).2]
    exact (IsMarked.π₀_levelMap_eq _ hp).trans
      (congrArg SSet.π₀.mk ((levelMap_pointSimplex _ x).trans (levelMap_zero x _)))
  obtain ⟨κ⟩ := HoPoint.nonempty_iso_of_π₀_eq (hZ := hA.segal 1) (p := ⟨edgeOf A y 2 3⟩)
    (q := ⟨edgeOf A y 2 2⟩) (hp.trans y₂.symm)
  let κ₁ : hA.Cell (edgeOf A y 2 3) (edgeOf A y 2 2) := κ.hom
  have : IsIso κ₁ := κ.isIso_hom
  have : IsIso (hQ.mapEdge hA p a) := hQ.isIso_mapCell hA p a
  have : IsIso (hQ.mapEdge hA p b) := hQ.isIso_mapCell hA p b
  obtain ⟨X, hX⟩ := IsPinned.IsTriangleData.exists_iso_left hA
    (IsPinned.IsTriangleData.map hQ hA p hd) κ₁
  obtain ⟨u⟩ := HoPoint.nonempty_iso_of_π₀_eq (hZ := hA.segal 1) (p := ⟨edgeOf A y 1 1⟩)
    (q := ⟨pointSimplex 1 x⟩) y₁
  let ψ : hA.Cell (edgeOf A y 1 2) (pointSimplex 1 x) := inv X ≫ u.hom
  have : IsIso ψ := IsIso.comp_isIso
  obtain ⟨d, θ₁, _, -⟩ := h.exists_edge_of_iso (edgeOf Q ω 1 2)
    (IsPinned.mapPoint_edgeOf p ω 1 2) ψ
  obtain ⟨θ⟩ := HoPoint.nonempty_iso_of_π₀_eq (hZ := hQ.segal 1) (p := ⟨edgeOf Q ω 2 3⟩)
    (q := ⟨mapPoint j c⟩) hc
  let θ₂ : hQ.Cell (edgeOf Q ω 2 3) (mapPoint j c) := θ.hom
  have : IsIso θ₂ := θ.isIso_hom
  obtain ⟨ω₁, α, β, _, _, _, _, -, -, Θ, _, -, e₂, -, -, h₁⟩ := h.exists_carried hd d c θ₁ θ₂
  generalize inv (hQ.edgeCell Θ 1 1) ≫ η ≫ hQ.edgeCell Θ 1 3 = η₁ at h₁
  generalize inv (hQ.edgeCell Θ 0 2) ≫ ε ≫ hQ.edgeCell Θ 2 2 = ε₁ at h₁
  have hz := h.mapPoint_base ω₁
  have he := h.imageEnd_unit_comp_counit h₁.right
  have : IsIso (hQ.imageEnd hA p hz η₁) := ⟨_, he, (hA.pointEnd_comm _ _).trans he⟩
  -- the left side moves over the inverse of the image of the unit
  obtain ⟨d', K, _, hK⟩ := h.exists_edge_of_iso (edgeOf Q (mapPoint j ω₁) 1 2)
    (IsPinned.mapPoint_edgeOf_point p hz 1 2) (inv (hQ.imageEnd hA p hz η₁))
  let τ := hP.mapCell hQ j (IsPinned.mapPoint_edgeOf j ω₁ 2 3) rfl (𝟙 _)
  have : IsIso τ := hP.isIso_mapCell hQ j _
  obtain ⟨ωP, aP, bP, hα, hβ, ηP, εP, hd', -, e₂'⟩ :=
    h.exists_corrected h₁ d' (edgeOf P ω₁ 2 3) K τ (by
      rw [h.mapCell_image, hK, Category.comp_id]
      exact IsIso.hom_inv_id (hQ.imageEnd hA p hz η₁))
  exact ⟨ωP, aP, bP, hα, hβ, ηP, εP, hd', e₂'.trans e₂⟩

end IsPointFibre

end CobordismGeneral.Values
