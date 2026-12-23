import Canon.Bridge.Proofs.HigherCat.PointedMorita.Base.FibreImages
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Base.UnitIso
import Canon.Bridge.Proofs.HigherCat.Duals.Reflect

/-!
# Adjunctions in the fibre over a point with a diagonal

Let `p : Q ⟶ A` have the diagonal section and let `P` be its fibre over a point.  An edge `c` of
`P` at the base object whose image has a unit and a counit in `Q` has an adjoint in `P`, provided
the image in `A` of the adjoint of `Q` is degenerate up to paths after composition with a further
edge.  The image of `c` being isomorphic to the degenerate edge, so is that of its adjoint, which
therefore moves into the fibre; the images of the unit and the counit are then endomorphisms of
the degenerate edge, and an automorphism at the base object corrects them to identities.

## Main results

* `HigherCat.Bridge.IsBasedFibre.exists_isAdjunctionCell`
* `HigherCat.Bridge.IsBasedFibre.exists_rightAdjoint`, `exists_leftAdjoint`
-/

universe u

open CategoryTheory Simplicial Opposite

namespace HigherCat.Bridge.IsBasedFibre

/-- The degenerate simplex of dimension zero on a point is the point. -/
theorem pointSimplex_zero {W : SimplicialObject (SimplicialObject SSet.{u})} (x : levelPoint W 0) :
    pointSimplex 0 x = x := by
  unfold pointSimplex
  rw [show SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 _ from Subsingleton.elim _ _]
  simp [levelMap]

variable {SP SQ SA : Type u} {P Q A : SimplicialObject (SimplicialObject SSet.{u})}
  {j : P ⟶ Q} {p : Q ⟶ A} {Δ : A ⟶ Q} {x : levelPoint A 0} {o : levelPoint P 0}
  {σP : P _⦋0⦌ ⟶ discreteSpace SP} {σQ : Q _⦋0⦌ ⟶ discreteSpace SQ}
  {σA : A _⦋0⦌ ⟶ discreteSpace SA} (h : IsBasedFibre j p Δ x o σP σQ σA)

include h

/-- A cell between edges of the image of a simplex of the fibre whose image is the identity comes
from the fibre. -/
theorem exists_lift_edge {N : ℕ} {z : levelPoint P N} {i k i' k' : Fin (N + 1)}
    (f : h.markedQ.isPinned.Cell (edgeOf Q (mapPoint j z) i k)
      (edgeOf Q (mapPoint j z) i' k'))
    (hf : h.markedQ.isPinned.imageEnd h.markedA.isPinned p (h.mapPoint_base z) f = 𝟙 _) :
    ∃ g : h.markedP.isPinned.Cell (edgeOf P z i k) (edgeOf P z i' k'),
      h.markedP.isPinned.mapEdge h.markedQ.isPinned j g = f := by
  obtain ⟨f', hf'⟩ := HoPoint.exists_arrow_eq (hZ := h.markedQ.isPinned.segal 1)
    (HoPoint.arrow f) (p := ⟨mapPoint j (edgeOf P z i k)⟩)
    (q := ⟨mapPoint j (edgeOf P z i' k')⟩)
    (IsPinned.mapPoint_edgeOf j z i k).symm (IsPinned.mapPoint_edgeOf j z i' k').symm
  obtain ⟨g, hg⟩ := h.exists_lift f' (HoPoint.arrow_injective (by
    rw [IsPinned.arrow_mapCell, hf', ← IsPinned.arrow_imageEnd _ h.markedA.isPinned p
      (hω := h.mapPoint_base z), hf]))
  refine ⟨g, HoPoint.arrow_injective ?_⟩
  rw [IsPinned.arrow_mapEdge, ← hf', ← hg, IsPinned.arrow_mapCell]

/-- A cell of the fibre between edges with invertible image is invertible. -/
theorem isIso_of_isIso_mapEdge {N : ℕ} {z : levelPoint P N} {i k i' k' : Fin (N + 1)}
    (g : h.markedP.isPinned.Cell (edgeOf P z i k) (edgeOf P z i' k'))
    (hg : IsIso (h.markedP.isPinned.mapEdge h.markedQ.isPinned j g)) : IsIso g := by
  refine h.isIso_of_isIso_map g ((HoPoint.isIso_iff _).2 ?_)
  rw [IsPinned.arrow_mapCell, ← IsPinned.arrow_mapEdge _ h.markedQ.isPinned j g]
  exact (HoPoint.isIso_iff _).1 hg

/-- A unit and a counit in `Q` on two sides isomorphic to edges of the fibre, one of them at the
base object, give an adjunction in the fibre. -/
theorem exists_isAdjunctionCell {ω : levelPoint Q 4}
    {a : h.markedQ.isPinned.Cell (edgeOf Q ω 1 2) (edgeOf Q ω 3 4)}
    {b : h.markedQ.isPinned.Cell (edgeOf Q ω 0 1) (edgeOf Q ω 2 3)} [IsIso a] [IsIso b]
    {η : h.markedQ.isPinned.Cell (edgeOf Q ω 1 1) (edgeOf Q ω 1 3)}
    {ε : h.markedQ.isPinned.Cell (edgeOf Q ω 0 2) (edgeOf Q ω 2 2)}
    (hd : h.markedQ.isPinned.IsTriangleData a b η ε) (c d : levelPoint P 1)
    (θ₁ : h.markedQ.isPinned.Cell (edgeOf Q ω 1 2) (mapPoint j c)) [IsIso θ₁]
    (θ₂ : h.markedQ.isPinned.Cell (edgeOf Q ω 2 3) (mapPoint j d)) [IsIso θ₂]
    (ho : SSet.π₀.mk (startOf (mapPoint j c)) = SSet.π₀.mk (mapPoint Δ x) ∨
      SSet.π₀.mk (endOf (mapPoint j c)) = SSet.π₀.mk (mapPoint Δ x)) :
    ∃ ωP : levelPoint P 4, AdmitsAdjoints.IsAdjunctionCell P ωP ∧
      SSet.π₀.mk (edgeOf P ωP 1 2) = SSet.π₀.mk c ∧
      SSet.π₀.mk (edgeOf P ωP 2 3) = SSet.π₀.mk d := by
  have hP := h.markedP.isPinned
  have hQ := h.markedQ.isPinned
  have hA := h.markedA.isPinned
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
  refine ⟨ωP, ?_, e₁, e₂⟩
  -- the identifications of the copies in the fibre
  obtain ⟨α⟩ := HoPoint.nonempty_iso_of_π₀_eq (hZ := hP.segal 1) (p := ⟨edgeOf P ωP 1 2⟩)
    (q := ⟨edgeOf P ωP 3 4⟩) (e₁.trans e₃.symm)
  obtain ⟨β⟩ := HoPoint.nonempty_iso_of_π₀_eq (hZ := hP.segal 1) (p := ⟨edgeOf P ωP 0 1⟩)
    (q := ⟨edgeOf P ωP 2 3⟩) (e₀.trans e₂.symm)
  let α₁ : hP.Cell (edgeOf P ωP 1 2) (edgeOf P ωP 3 4) := α.hom
  let β₁ : hP.Cell (edgeOf P ωP 0 1) (edgeOf P ωP 2 3) := β.hom
  have : IsIso α₁ := α.isIso_hom
  have : IsIso β₁ := β.isIso_hom
  let a' := hP.mapEdge hQ j α₁
  let b' := hP.mapEdge hQ j β₁
  have : IsIso a' := hP.isIso_mapCell hQ j α₁
  have : IsIso b' := hP.isIso_mapCell hQ j β₁
  -- the first transport
  let z := mapPoint j ωP
  obtain ⟨w₁⟩ : Nonempty ((⟨mapPoint j c⟩ : HoPoint (hQ.segal 1)) ≅ ⟨edgeOf Q z 1 2⟩) :=
    HoPoint.nonempty_iso_of_π₀_eq (p := ⟨_⟩) (q := ⟨_⟩)
      ((π₀_mapPoint_eq j e₁.symm).trans
        (congrArg SSet.π₀.mk (IsPinned.mapPoint_edgeOf j ωP 1 2)))
  obtain ⟨w₂⟩ : Nonempty ((⟨mapPoint j d⟩ : HoPoint (hQ.segal 1)) ≅ ⟨edgeOf Q z 2 3⟩) :=
    HoPoint.nonempty_iso_of_π₀_eq (p := ⟨_⟩) (q := ⟨_⟩)
      ((π₀_mapPoint_eq j e₂.symm).trans
        (congrArg SSet.π₀.mk (IsPinned.mapPoint_edgeOf j ωP 2 3)))
  let θ₁' : hQ.Cell (edgeOf Q ω 1 2) (edgeOf Q z 1 2) := θ₁ ≫ w₁.hom
  let θ₂' : hQ.Cell (edgeOf Q ω 2 3) (edgeOf Q z 2 3) := θ₂ ≫ w₂.hom
  have : IsIso θ₁' := inferInstanceAs (IsIso (θ₁ ≫ w₁.hom))
  have : IsIso θ₂' := inferInstanceAs (IsIso (θ₂ ≫ w₂.hom))
  obtain ⟨Θ, hΘ, t₀, t₁, t₂, t₃⟩ := h.markedQ.exists_transport
    (ω := ω) (ω' := z) (b ≫ θ₂' ≫ inv b') θ₁' θ₂' (inv a ≫ θ₁' ≫ a')
  have h₁ := IsPinned.IsTriangleData.transport hQ hd (Θ := Θ) (a' := a') (b' := b')
    (η' := inv (hQ.edgeCell Θ 1 1) ≫ η ≫ hQ.edgeCell Θ 1 3)
    (ε' := inv (hQ.edgeCell Θ 0 2) ≫ ε ≫ hQ.edgeCell Θ 2 2)
    (by rw [t₁, t₃, IsIso.hom_inv_id_assoc])
    (by rw [t₀, t₂]; simp)
    (by simp) (by simp)
  generalize inv (hQ.edgeCell Θ 1 1) ≫ η ≫ hQ.edgeCell Θ 1 3 = η₁ at h₁
  generalize inv (hQ.edgeCell Θ 0 2) ≫ ε ≫ hQ.edgeCell Θ 2 2 = ε₁ at h₁
  -- the images of the unit and the counit
  have hz := h.mapPoint_base ωP
  have right : ∀ {η' : hQ.Cell (edgeOf Q z 1 1) (edgeOf Q z 1 3)}
      {ε' : hQ.Cell (edgeOf Q z 0 2) (edgeOf Q z 2 2)},
      hQ.IsTriangleData a' b' η' ε' →
      hQ.imageEnd hA p hz η' ≫ hQ.imageEnd hA p hz ε' = 𝟙 _ := by
    intro η' ε' hd'
    have e := congrArg (hQ.imageEnd hA p hz) hd'.right
    rw [IsPinned.rightZigzag, hQ.imageEnd_comp hA p, hQ.imageEnd_hcomp hA p,
      hQ.imageEnd_hcomp hA p, hQ.imageEnd_id hA p, hQ.imageEnd_id hA p, Category.id_comp,
      Category.comp_id] at e
    exact e.trans (h.imageEnd_mapEdge β₁)
  have he := right h₁
  have he' := (hA.pointEnd_comm _ _).trans he
  have : IsIso (hQ.imageEnd hA p hz ε₁) := ⟨_, he', he⟩
  -- the automorphism which corrects them
  obtain ⟨K, hK, hKe⟩ := h.exists_automorphism hz (i := (1 : Fin 5)) (k := 2) (by decide)
    (by
      refine ho.imp (fun e => ?_) (fun e => ?_)
      · rw [← (IsPinned.levelMap_edge_vertex z (i := 1) (j := 2) (by decide)).1]
        refine Eq.trans ?_ e
        refine IsMarked.π₀_levelMap_eq _ ?_
        rw [← IsPinned.mapPoint_edgeOf]
        exact π₀_mapPoint_eq j e₁
      · rw [← (IsPinned.levelMap_edge_vertex z (i := 1) (j := 2) (by decide)).2]
        refine Eq.trans ?_ e
        refine IsMarked.π₀_levelMap_eq _ ?_
        rw [← IsPinned.mapPoint_edgeOf]
        exact π₀_mapPoint_eq j e₁)
    (hQ.imageEnd hA p hz ε₁)
  obtain ⟨Φ, hΦ, u₀, u₁, u₂, u₃⟩ := h.markedQ.exists_transport
    (ω := z) (ω' := z) (𝟙 _) K (𝟙 _) (inv a' ≫ K ≫ a')
  have h₂ := IsPinned.IsTriangleData.transport hQ h₁ (Θ := Φ) (a' := a') (b' := b')
    (η' := inv (hQ.edgeCell Φ 1 1) ≫ η₁ ≫ hQ.edgeCell Φ 1 3)
    (ε' := inv (hQ.edgeCell Φ 0 2) ≫ ε₁ ≫ hQ.edgeCell Φ 2 2)
    (by rw [u₁, u₃, IsIso.hom_inv_id_assoc])
    (by rw [u₀, u₂, Category.comp_id, Category.id_comp])
    (by simp) (by simp)
  have hη : hQ.imageEnd hA p hz (inv (hQ.edgeCell Φ 1 1) ≫ η₁ ≫ hQ.edgeCell Φ 1 3) = 𝟙 _ := by
    have e₁₁ : inv (hQ.edgeCell Φ 1 1) = 𝟙 _ :=
      IsIso.inv_eq_of_hom_inv_id (by rw [hQ.edgeCell_self Φ, Category.comp_id])
    rw [e₁₁, Category.id_comp,
      hQ.edgeCell_eq_hcomp Φ (j := 2) (by decide : (1 : Fin 5) ≤ 2) (by decide : (2 : Fin 5) ≤ 3),
      u₁, u₂, hQ.imageEnd_comp hA p, hQ.imageEnd_hcomp hA p, hKe, hQ.imageEnd_id hA p,
      Category.comp_id, he]
  have hε := right h₂
  rw [hη, Category.id_comp] at hε
  generalize inv (hQ.edgeCell Φ 1 1) ≫ η₁ ≫ hQ.edgeCell Φ 1 3 = η₂ at h₂ hη
  generalize inv (hQ.edgeCell Φ 0 2) ≫ ε₁ ≫ hQ.edgeCell Φ 2 2 = ε₂ at h₂ hε
  -- the lift
  obtain ⟨ηP, rfl⟩ := h.exists_lift_edge η₂ hη
  obtain ⟨εP, rfl⟩ := h.exists_lift_edge ε₂ hε
  have : IsIso (hP.leftZigzag α₁ β₁ ηP εP) := h.isIso_of_isIso_mapEdge _ (by
    rw [hP.mapCell_leftZigzag hQ j]
    rw [show hQ.leftZigzag a' b' _ _ = inv a' from
      IsIso.eq_inv_of_hom_inv_id h₂.left]
    infer_instance)
  have hr : IsIso (hP.rightZigzag ηP εP) := h.isIso_of_isIso_mapEdge _ (by
    rw [hP.mapCell_rightZigzag hQ j, h₂.right]
    infer_instance)
  exact hP.isAdjunctionCell_of_isIso_zigzag α₁ β₁ ηP εP inferInstance hr

/-- An edge of the fibre starting at the base object whose image is the left side of a unit and a
counit has a right adjoint. -/
theorem exists_rightAdjoint {ω : levelPoint Q 4}
    {a : h.markedQ.isPinned.Cell (edgeOf Q ω 1 2) (edgeOf Q ω 3 4)}
    {b : h.markedQ.isPinned.Cell (edgeOf Q ω 0 1) (edgeOf Q ω 2 3)} [IsIso a] [IsIso b]
    {η : h.markedQ.isPinned.Cell (edgeOf Q ω 1 1) (edgeOf Q ω 1 3)}
    {ε : h.markedQ.isPinned.Cell (edgeOf Q ω 0 2) (edgeOf Q ω 2 2)}
    (hd : h.markedQ.isPinned.IsTriangleData a b η ε) (c : levelPoint P 1)
    (hc : SSet.π₀.mk (edgeOf Q ω 1 2) = SSet.π₀.mk (mapPoint j c))
    (ho : SSet.π₀.mk (startOf c) = SSet.π₀.mk o) (t : levelPoint A 2)
    (ht₂ : SSet.π₀.mk (edgeOf A t 0 1) = SSet.π₀.mk (mapPoint p (edgeOf Q ω 2 3)))
    (ht₁ : SSet.π₀.mk (edgeOf A t 0 2) = SSet.π₀.mk (pointSimplex 1 x)) :
    ∃ ωP : levelPoint P 4, AdmitsAdjoints.IsAdjunctionCell P ωP ∧
      SSet.π₀.mk (edgeOf P ωP 1 2) = SSet.π₀.mk c := by
  have hQ := h.markedQ.isPinned
  have hA := h.markedA.isPinned
  let y := mapPoint p ω
  have hp : SSet.π₀.mk (edgeOf A y 1 2) = SSet.π₀.mk (pointSimplex 1 x) := by
    rw [← IsPinned.mapPoint_edgeOf]
    exact (π₀_mapPoint_eq p hc).trans (congrArg SSet.π₀.mk (h.mapPoint_base c))
  have hs : SSet.π₀.mk (startOf (mapPoint j c)) = SSet.π₀.mk (mapPoint Δ x) := by
    rw [startOf, levelMap_mapPoint]
    exact (π₀_mapPoint_eq j ho).trans h.diag_base
  have h₁ : SSet.π₀.mk (levelMap (SimplexCategory.const ⦋0⦌ ⦋4⦌ (1 : Fin 5)) ω) =
      SSet.π₀.mk (mapPoint Δ x) := by
    rw [← (IsPinned.levelMap_edge_vertex ω (i := 1) (j := 2) (by decide)).1]
    exact (IsMarked.π₀_levelMap_eq _ hc).trans hs
  have y₁ : SSet.π₀.mk (edgeOf A y 1 1) = SSet.π₀.mk (pointSimplex 1 x) := by
    rw [edgeOf_self]
    refine IsMarked.π₀_levelMap_eq _ ?_
    rw [← (IsPinned.levelMap_edge_vertex y (i := 1) (j := 2) (by decide)).1]
    exact (IsMarked.π₀_levelMap_eq _ hp).trans
      (congrArg SSet.π₀.mk ((levelMap_pointSimplex _ x).trans (pointSimplex_zero x)))
  have y₂ : SSet.π₀.mk (edgeOf A y 2 2) = SSet.π₀.mk (pointSimplex 1 x) := by
    rw [edgeOf_self]
    refine IsMarked.π₀_levelMap_eq _ ?_
    rw [← (IsPinned.levelMap_edge_vertex y (i := 1) (j := 2) (by decide)).2]
    exact (IsMarked.π₀_levelMap_eq _ hp).trans
      (congrArg SSet.π₀.mk ((levelMap_pointSimplex _ x).trans (pointSimplex_zero x)))
  obtain ⟨κ⟩ := HoPoint.nonempty_iso_of_π₀_eq (hZ := hA.segal 1) (p := ⟨edgeOf A y 1 2⟩)
    (q := ⟨edgeOf A y 2 2⟩) (hp.trans y₂.symm)
  let κ₁ : hA.Cell (edgeOf A y 1 2) (edgeOf A y 2 2) := κ.hom
  have : IsIso κ₁ := κ.isIso_hom
  have : IsIso (hQ.mapEdge hA p a) := hQ.isIso_mapCell hA p a
  have : IsIso (hQ.mapEdge hA p b) := hQ.isIso_mapCell hA p b
  obtain ⟨X, hX⟩ := IsPinned.IsTriangleData.exists_iso_right hA
    (IsPinned.IsTriangleData.map hQ hA p hd) κ₁
  obtain ⟨u⟩ : Nonempty ((⟨pointSimplex 1 x⟩ : HoPoint (hA.segal 1)) ≅ ⟨edgeOf A y 1 1⟩) :=
    HoPoint.nonempty_iso_of_π₀_eq (p := ⟨_⟩) (q := ⟨_⟩) y₁.symm
  obtain ⟨v⟩ : Nonempty ((⟨edgeOf A y 2 3⟩ : HoPoint (hA.segal 1)) ≅
      ⟨mapPoint p (edgeOf Q ω 2 3)⟩) :=
    HoPoint.nonempty_iso_of_π₀_eq (p := ⟨_⟩) (q := ⟨_⟩)
      (congrArg SSet.π₀.mk (IsPinned.mapPoint_edgeOf p ω 2 3).symm)
  obtain ⟨d, ⟨φ⟩⟩ := h.exists_edge_lift (edgeOf Q ω 2 3) (by
      rw [endOf, (IsPinned.levelMap_edge_vertex ω (i := 2) (j := 3) (by decide)).2]
      exact (h.markedQ.π₀_eq_of_cell (hQ.startCell (by decide) (by decide) (inv a))).trans h₁)
    t ht₂ ht₁ (u ≪≫ @asIso _ _ _ _ X hX ≪≫ v)
  obtain ⟨θ⟩ := HoPoint.nonempty_iso_of_π₀_eq (hZ := hQ.segal 1) (p := ⟨edgeOf Q ω 1 2⟩)
    (q := ⟨mapPoint j c⟩) hc
  obtain ⟨ωP, hω, e₁, -⟩ := @exists_isAdjunctionCell _ _ _ _ _ _ _ _ _ _ _ _ _ _ h _ _ _ _ _ _ _
    hd c d θ.hom θ.isIso_hom φ.hom φ.isIso_hom (Or.inl hs)
  exact ⟨ωP, hω, e₁⟩

/-- An edge of the fibre starting at the base object whose image is the right side of a unit and a
counit has a left adjoint. -/
theorem exists_leftAdjoint {ω : levelPoint Q 4}
    {a : h.markedQ.isPinned.Cell (edgeOf Q ω 1 2) (edgeOf Q ω 3 4)}
    {b : h.markedQ.isPinned.Cell (edgeOf Q ω 0 1) (edgeOf Q ω 2 3)} [IsIso a] [IsIso b]
    {η : h.markedQ.isPinned.Cell (edgeOf Q ω 1 1) (edgeOf Q ω 1 3)}
    {ε : h.markedQ.isPinned.Cell (edgeOf Q ω 0 2) (edgeOf Q ω 2 2)}
    (hd : h.markedQ.isPinned.IsTriangleData a b η ε) (c : levelPoint P 1)
    (hc : SSet.π₀.mk (edgeOf Q ω 2 3) = SSet.π₀.mk (mapPoint j c))
    (ho : SSet.π₀.mk (startOf c) = SSet.π₀.mk o) (t : levelPoint A 2)
    (ht₂ : SSet.π₀.mk (edgeOf A t 0 1) = SSet.π₀.mk (mapPoint p (edgeOf Q ω 1 2)))
    (ht₁ : SSet.π₀.mk (edgeOf A t 0 2) = SSet.π₀.mk (pointSimplex 1 x)) :
    ∃ ωP : levelPoint P 4, AdmitsAdjoints.IsAdjunctionCell P ωP ∧
      SSet.π₀.mk (edgeOf P ωP 2 3) = SSet.π₀.mk c := by
  have hQ := h.markedQ.isPinned
  have hA := h.markedA.isPinned
  let y := mapPoint p ω
  have hp : SSet.π₀.mk (edgeOf A y 2 3) = SSet.π₀.mk (pointSimplex 1 x) := by
    rw [← IsPinned.mapPoint_edgeOf]
    exact (π₀_mapPoint_eq p hc).trans (congrArg SSet.π₀.mk (h.mapPoint_base c))
  have h₂ : SSet.π₀.mk (levelMap (SimplexCategory.const ⦋0⦌ ⦋4⦌ (2 : Fin 5)) ω) =
      SSet.π₀.mk (mapPoint Δ x) := by
    rw [← (IsPinned.levelMap_edge_vertex ω (i := 2) (j := 3) (by decide)).1]
    refine (IsMarked.π₀_levelMap_eq _ hc).trans ?_
    rw [levelMap_mapPoint]
    exact (π₀_mapPoint_eq j ho).trans h.diag_base
  have y₂ : SSet.π₀.mk (edgeOf A y 2 2) = SSet.π₀.mk (pointSimplex 1 x) := by
    rw [edgeOf_self]
    refine IsMarked.π₀_levelMap_eq _ ?_
    rw [← (IsPinned.levelMap_edge_vertex y (i := 2) (j := 3) (by decide)).1]
    exact (IsMarked.π₀_levelMap_eq _ hp).trans
      (congrArg SSet.π₀.mk ((levelMap_pointSimplex _ x).trans (pointSimplex_zero x)))
  have y₁ : SSet.π₀.mk (edgeOf A y 1 1) = SSet.π₀.mk (pointSimplex 1 x) := by
    rw [edgeOf_self]
    refine IsMarked.π₀_levelMap_eq _ ?_
    refine (h.markedA.π₀_eq_of_cell
      (hA.startCell (by decide) (by decide) (hQ.mapEdge hA p a))).trans ?_
    rw [← (IsPinned.levelMap_edge_vertex y (i := 2) (j := 3) (by decide)).2]
    exact (IsMarked.π₀_levelMap_eq _ hp).trans
      (congrArg SSet.π₀.mk ((levelMap_pointSimplex _ x).trans (pointSimplex_zero x)))
  obtain ⟨κ⟩ := HoPoint.nonempty_iso_of_π₀_eq (hZ := hA.segal 1) (p := ⟨edgeOf A y 2 3⟩)
    (q := ⟨edgeOf A y 2 2⟩) (hp.trans y₂.symm)
  let κ₁ : hA.Cell (edgeOf A y 2 3) (edgeOf A y 2 2) := κ.hom
  have : IsIso κ₁ := κ.isIso_hom
  have : IsIso (hQ.mapEdge hA p a) := hQ.isIso_mapCell hA p a
  have : IsIso (hQ.mapEdge hA p b) := hQ.isIso_mapCell hA p b
  obtain ⟨X, hX⟩ := IsPinned.IsTriangleData.exists_iso_left hA
    (IsPinned.IsTriangleData.map hQ hA p hd) κ₁
  obtain ⟨u⟩ : Nonempty ((⟨pointSimplex 1 x⟩ : HoPoint (hA.segal 1)) ≅ ⟨edgeOf A y 1 1⟩) :=
    HoPoint.nonempty_iso_of_π₀_eq (p := ⟨_⟩) (q := ⟨_⟩) y₁.symm
  obtain ⟨v⟩ : Nonempty ((⟨edgeOf A y 1 2⟩ : HoPoint (hA.segal 1)) ≅
      ⟨mapPoint p (edgeOf Q ω 1 2)⟩) :=
    HoPoint.nonempty_iso_of_π₀_eq (p := ⟨_⟩) (q := ⟨_⟩)
      (congrArg SSet.π₀.mk (IsPinned.mapPoint_edgeOf p ω 1 2).symm)
  obtain ⟨d, ⟨φ⟩⟩ := h.exists_edge_lift (edgeOf Q ω 1 2) (by
      rw [endOf, (IsPinned.levelMap_edge_vertex ω (i := 1) (j := 2) (by decide)).2]
      exact h₂)
    t ht₂ ht₁ (u ≪≫ @asIso _ _ _ _ X hX ≪≫ v)
  obtain ⟨θ⟩ := HoPoint.nonempty_iso_of_π₀_eq (hZ := hQ.segal 1) (p := ⟨edgeOf Q ω 2 3⟩)
    (q := ⟨mapPoint j c⟩) hc
  have hφ : SSet.π₀.mk (endOf (mapPoint j d)) = SSet.π₀.mk (mapPoint Δ x) :=
    ((h.markedQ.π₀_eq_of_cell (hQ.face _
      (IsPinned.levelMap_edge_vertex ω (i := 1) (j := 2) (by decide)).2 rfl φ.hom)).symm).trans h₂
  obtain ⟨ωP, hω, -, e₂⟩ := @exists_isAdjunctionCell _ _ _ _ _ _ _ _ _ _ _ _ _ _ h _ _ _ _ _ _ _
    hd d c φ.hom φ.isIso_hom θ.hom θ.isIso_hom (Or.inr hφ)
  exact ⟨ωP, hω, e₂⟩

end HigherCat.Bridge.IsBasedFibre
