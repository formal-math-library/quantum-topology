import Canon.Bridge.Proofs.HigherCat.PointedMorita.Base.CellMap
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Base.Marked
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Formal.Globular

/-!
# Fibres of marked bisimplicial spaces over a point with a diagonal

Let `p : Q ⟶ A` be a map of marked bisimplicial spaces with a section, the diagonal, and let `P`
be its fibre over a point `x`, row by row, with a base object over the diagonal of `x`.  Then an
edge of `Q` ending at the diagonal whose image is isomorphic to the degenerate edge and is, after
composition with a further edge, degenerate up to paths, is isomorphic to an edge of `P`.

## Main definitions and results

* `HigherCat.Bridge.IsBasedFibre`
* `HigherCat.Bridge.IsBasedFibre.exists_lift`, `exists_edge_lift`
* `HigherCat.Bridge.IsMarked.exists_transport`
-/

universe u

open CategoryTheory Simplicial Opposite

namespace HigherCat.Bridge

/-- Invertible cells between the edges of the spines of two 4-simplices come from one invertible
cell between the simplices. -/
theorem IsMarked.exists_transport {W : SimplicialObject (SimplicialObject SSet.{u})} {S : Type u}
    {σ : W _⦋0⦌ ⟶ discreteSpace S} (h : IsMarked σ) {ω ω' : levelPoint W 4}
    (θ₀ : h.isPinned.Cell (edgeOf W ω 0 1) (edgeOf W ω' 0 1))
    (θ₁ : h.isPinned.Cell (edgeOf W ω 1 2) (edgeOf W ω' 1 2))
    (θ₂ : h.isPinned.Cell (edgeOf W ω 2 3) (edgeOf W ω' 2 3))
    (θ₃ : h.isPinned.Cell (edgeOf W ω 3 4) (edgeOf W ω' 3 4))
    [IsIso θ₀] [IsIso θ₁] [IsIso θ₂] [IsIso θ₃] :
    ∃ Θ : h.isPinned.Cell ω ω', IsIso Θ ∧ h.isPinned.edgeCell Θ 0 1 = θ₀ ∧
      h.isPinned.edgeCell Θ 1 2 = θ₁ ∧ h.isPinned.edgeCell Θ 2 3 = θ₂ ∧
      h.isPinned.edgeCell Θ 3 4 = θ₃ := by
  have hW := h.isPinned
  have key : ∀ {i j k : Fin 5} (hij : i ≤ j) (hjk : j ≤ k)
      (α : hW.Cell (edgeOf W ω i j) (edgeOf W ω' i j))
      (β : hW.Cell (edgeOf W ω j k) (edgeOf W ω' j k)) [IsIso α] [IsIso β],
      ∃ w : hW.Cell (triangleOf W ω i j k) (triangleOf W ω' i j k), IsIso w ∧
        hW.face _ (IsPinned.levelMap_δ_two ω i j k) (IsPinned.levelMap_δ_two ω' i j k) w = α ∧
        hW.face _ (IsPinned.levelMap_δ_zero ω hij hjk) (IsPinned.levelMap_δ_zero ω' hij hjk) w =
          β := by
    intro i j k hij hjk α β _ _
    obtain ⟨w, hw, -⟩ := hW.existsUnique_two (IsPinned.levelMap_δ_two ω i j k)
      (IsPinned.levelMap_δ_zero ω hij hjk) (IsPinned.levelMap_δ_two ω' i j k)
      (IsPinned.levelMap_δ_zero ω' hij hjk) α β
    obtain ⟨v, hv, -⟩ := hW.existsUnique_two (IsPinned.levelMap_δ_two ω' i j k)
      (IsPinned.levelMap_δ_zero ω' hij hjk) (IsPinned.levelMap_δ_two ω i j k)
      (IsPinned.levelMap_δ_zero ω hij hjk) (inv α) (inv β)
    refine ⟨w, ⟨v, ?_, ?_⟩, hw⟩
    · refine (hW.existsUnique_two (IsPinned.levelMap_δ_two ω i j k)
        (IsPinned.levelMap_δ_zero ω hij hjk) (IsPinned.levelMap_δ_two ω i j k)
        (IsPinned.levelMap_δ_zero ω hij hjk) (𝟙 _) (𝟙 _)).unique ⟨?_, ?_⟩
        ⟨hW.face_id _ _, hW.face_id _ _⟩
      · rw [hW.face_comp _ _ (IsPinned.levelMap_δ_two ω' i j k), hw.1, hv.1, IsIso.hom_inv_id]
      · rw [hW.face_comp _ _ (IsPinned.levelMap_δ_zero ω' hij hjk), hw.2, hv.2,
          IsIso.hom_inv_id]
    · refine (hW.existsUnique_two (IsPinned.levelMap_δ_two ω' i j k)
        (IsPinned.levelMap_δ_zero ω' hij hjk) (IsPinned.levelMap_δ_two ω' i j k)
        (IsPinned.levelMap_δ_zero ω' hij hjk) (𝟙 _) (𝟙 _)).unique ⟨?_, ?_⟩
        ⟨hW.face_id _ _, hW.face_id _ _⟩
      · rw [hW.face_comp _ _ (IsPinned.levelMap_δ_two ω i j k), hw.1, hv.1, IsIso.inv_hom_id]
      · rw [hW.face_comp _ _ (IsPinned.levelMap_δ_zero ω hij hjk), hw.2, hv.2, IsIso.inv_hom_id]
  obtain ⟨α, _, hα₂, hα₀⟩ := key (i := 0) (j := 1) (k := 2) (by decide) (by decide) θ₀ θ₁
  obtain ⟨β, _, hβ₂, hβ₀⟩ := key (i := 2) (j := 3) (k := 4) (by decide) (by decide) θ₂ θ₃
  obtain ⟨Θ, hΘ, h₁, h₂⟩ := h.exists_cell_four α β
  have hα : hW.triangleFace Θ 0 1 2 = α := by
    refine Eq.trans (HoPoint.arrow_injective ?_) h₁
    rw [IsPinned.triangleFace, hW.arrow_face, hW.arrow_face,
      show SimplexCategory.mkOfLeComp (n := 4) 0 (0 ⊔ 1) (0 ⊔ 1 ⊔ 2) le_sup_left le_sup_left =
        SimplexCategory.subinterval (n := 4) 0 2 (by omega) by decide]
  have hβ : hW.triangleFace Θ 2 3 4 = β := by
    refine Eq.trans (HoPoint.arrow_injective ?_) h₂
    rw [IsPinned.triangleFace, hW.arrow_face, hW.arrow_face,
      show SimplexCategory.mkOfLeComp (n := 4) 2 (2 ⊔ 3) (2 ⊔ 3 ⊔ 4) le_sup_left le_sup_left =
        SimplexCategory.subinterval (n := 4) 2 2 le_rfl by decide]
  refine ⟨Θ, hΘ, ?_, ?_, ?_, ?_⟩
  · rw [← hα₂, ← hα]
    exact (hW.face_triangleFace Θ _ _ _ _ _ _ (by decide) _ _).symm
  · rw [← hα₀, ← hα]
    exact (hW.face_triangleFace Θ _ _ _ _ _ _ (by decide) _ _).symm
  · rw [← hβ₂, ← hβ]
    exact (hW.face_triangleFace Θ _ _ _ _ _ _ (by decide) _ _).symm
  · rw [← hβ₀, ← hβ]
    exact (hW.face_triangleFace Θ _ _ _ _ _ _ (by decide) _ _).symm

variable {P Q A : SimplicialObject (SimplicialObject SSet.{u})}

/-- The point of a row given by the degeneracies of a point of level `(0, 0)`. -/
noncomputable def basePoint (x : levelPoint A 0) (a : SimplexCategoryᵒᵖ) :
    terminalSpace ⟶ A.obj a :=
  pointMap (A _⦋0⦌) x ≫ A.map (SimplexCategory.const a.unop ⦋0⦌ 0).op

/-- The point of a row given by the degeneracies of a point, at level `0`. -/
theorem basePoint_app_zero (x : levelPoint A 0) (n : ℕ)
    (z : (terminalSpace.{u} _⦋0⦌) _⦋0⦌) :
    ((basePoint x (op ⦋n⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) z = pointSimplex n x :=
  congrArg (((A.map (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0).op).app (op ⦋0⦌)).app (op ⦋0⦌))
    (pointMap_app_zero (A _⦋0⦌) x z)

variable {SP SQ SA : Type u}

/-- `P` is, row by row, the fibre of `p` over the point `x`; `p` has the section `Δ` and the
object `o` lies over the diagonal of `x`; all three spaces are marked. -/
structure IsBasedFibre (j : P ⟶ Q) (p : Q ⟶ A) (Δ : A ⟶ Q) (x : levelPoint A 0)
    (o : levelPoint P 0) (σP : P _⦋0⦌ ⟶ discreteSpace SP) (σQ : Q _⦋0⦌ ⟶ discreteSpace SQ)
    (σA : A _⦋0⦌ ⟶ discreteSpace SA) : Prop where
  markedP : IsMarked σP
  markedQ : IsMarked σQ
  markedA : IsMarked σA
  fibre : ∀ a, IsFibreOver (j.app a) (p.app a) (basePoint x a)
  diag : Δ ≫ p = 𝟙 A
  diag_base : SSet.π₀.mk (mapPoint j o) = SSet.π₀.mk (mapPoint Δ x)

/-- Images of points in one path component are in one path component. -/
theorem π₀_mapPoint_eq (φ : P ⟶ Q) {a : ℕ} {s t : levelPoint P a}
    (e : SSet.π₀.mk s = SSet.π₀.mk t) :
    SSet.π₀.mk (mapPoint φ s) = SSet.π₀.mk (mapPoint φ t) :=
  π₀_mk_app_eq ((φ.app (op ⦋a⦌)).app (op ⦋0⦌)) e

/-- The degenerate edge at a vertex. -/
theorem edgeOf_self {W : SimplicialObject (SimplicialObject SSet.{u})} {N : ℕ}
    (ω : levelPoint W N) (i : Fin (N + 1)) :
    edgeOf W ω i i =
      pointSimplex 1 (levelMap (SimplexCategory.const ⦋0⦌ ⦋N⦌ i) ω) := by
  refine (IsPinned.levelMap_levelMap ?_ ω).symm
  ext q
  fin_cases q <;> simp [SimplexCategory.mkOfLe]

namespace IsBasedFibre

variable {j : P ⟶ Q} {p : Q ⟶ A} {Δ : A ⟶ Q} {x : levelPoint A 0} {o : levelPoint P 0}
  {σP : P _⦋0⦌ ⟶ discreteSpace SP} {σQ : Q _⦋0⦌ ⟶ discreteSpace SQ}
  {σA : A _⦋0⦌ ⟶ discreteSpace SA} (h : IsBasedFibre j p Δ x o σP σQ σA)

include h

/-- The fibre goes to the degenerate simplices on the point. -/
theorem mapPoint_base {n : ℕ} (z : levelPoint P n) :
    mapPoint p (mapPoint j z) = pointSimplex n x :=
  (congrArg (fun φ => (φ.app (op ⦋0⦌)).app (op ⦋0⦌) z) (h.fibre (op ⦋n⦌)).w).trans
    (basePoint_app_zero x n _)

/-- The diagonal is a section. -/
theorem mapPoint_diag {n : ℕ} (z : levelPoint A n) : mapPoint p (mapPoint Δ z) = z :=
  congrArg (fun φ : A ⟶ A => mapPoint φ z) h.diag

/-- A cell between points of the fibre over the identity comes from the fibre. -/
theorem exists_lift {n : ℕ} {s t : levelPoint P n}
    (f : h.markedQ.isPinned.Cell (mapPoint j s) (mapPoint j t))
    (hf : h.markedQ.isPinned.mapCell h.markedA.isPinned p (h.mapPoint_base s) (h.mapPoint_base t)
      f = 𝟙 _) :
    ∃ g : h.markedP.isPinned.Cell s t,
      h.markedP.isPinned.mapCell h.markedQ.isPinned j rfl rfl g = f := by
  have e := congrArg HoPoint.arrow hf
  rw [IsPinned.arrow_mapCell, HoPoint.arrow_id] at e
  obtain ⟨γ, hs, ht, hγ⟩ := (h.fibre (op ⦋n⦌)).exists_arrow_lift s t (HoPoint.arrow f) rfl rfl
    (e.trans (congrArg HoArrow.id (h.mapPoint_base s).symm))
  obtain ⟨g, rfl⟩ := HoPoint.exists_arrow_eq (hZ := h.markedP.isPinned.segal n) γ (p := ⟨s⟩)
    (q := ⟨t⟩) hs ht
  exact ⟨g, HoPoint.arrow_injective ((IsPinned.arrow_mapCell _ _ _ g).trans hγ)⟩

/-- A cell of the fibre with invertible image is invertible. -/
theorem isIso_of_isIso_map {n : ℕ} {s t : levelPoint P n} (g : h.markedP.isPinned.Cell s t)
    (hg : IsIso (h.markedP.isPinned.mapCell h.markedQ.isPinned j rfl rfl g)) : IsIso g := by
  have : IsIso ((HoPoint.map (hZ := (h.fibre (op ⦋n⦌)).segal_fibre)
    (hZ' := (h.fibre (op ⦋n⦌)).segal_total) (j.app (op ⦋n⦌))).map g) := hg
  exact (h.fibre (op ⦋n⦌)).isIso_of_map g

/-- Two objects of the fibre with images in one path component are in one path component. -/
theorem π₀_eq_of_map_eq {s t : levelPoint P 0}
    (e : SSet.π₀.mk (mapPoint j s) = SSet.π₀.mk (mapPoint j t)) :
    SSet.π₀.mk s = SSet.π₀.mk t := by
  obtain ⟨f⟩ := HoPoint.nonempty_iso_of_π₀_eq (hZ := h.markedQ.isPinned.segal 0) (p := ⟨_⟩)
    (q := ⟨_⟩) e
  obtain ⟨g, -⟩ := h.exists_lift f.hom (h.markedA.isPinned.cell_zero_eq _ _)
  exact h.markedP.π₀_eq_of_cell g

/-- An edge of `Q` into the diagonal whose image is isomorphic to the degenerate edge and has a
composite degenerate up to paths is isomorphic to an edge of the fibre. -/
theorem exists_edge_lift (e : levelPoint Q 1)
    (he : SSet.π₀.mk (endOf e) = SSet.π₀.mk (mapPoint Δ x)) (t : levelPoint A 2)
    (ht₂ : SSet.π₀.mk (edgeOf A t 0 1) = SSet.π₀.mk (mapPoint p e))
    (ht₁ : SSet.π₀.mk (edgeOf A t 0 2) = SSet.π₀.mk (pointSimplex 1 x))
    (ψ : (⟨pointSimplex 1 x⟩ : HoPoint (h.markedA.isPinned.segal 1)) ≅ ⟨mapPoint p e⟩) :
    ∃ d : levelPoint P 1,
      Nonempty ((⟨e⟩ : HoPoint (h.markedQ.isPinned.segal 1)) ≅ ⟨mapPoint j d⟩) := by
  have hA := h.markedA.isPinned
  have hQ := h.markedQ.isPinned
  have hv : SSet.π₀.mk (levelMap (SimplexCategory.const ⦋0⦌ ⦋2⦌ (1 : Fin 3)) t) =
      SSet.π₀.mk x := by
    rw [← (IsPinned.levelMap_edge_vertex t (i := 0) (j := 1) (by decide)).2]
    refine ((IsMarked.π₀_levelMap_eq _ ht₂).trans ?_)
    rw [levelMap_mapPoint]
    exact (π₀_mapPoint_eq p he).trans (congrArg SSet.π₀.mk (h.mapPoint_diag x))
  -- the automorphism of the composite
  obtain ⟨u₀₁⟩ := HoPoint.nonempty_iso_of_π₀_eq (hZ := hA.segal 1) (p := ⟨_⟩) (q := ⟨_⟩) ht₂
  obtain ⟨u₁₁⟩ := HoPoint.nonempty_iso_of_π₀_eq (hZ := hA.segal 1) (p := ⟨pointSimplex 1 x⟩)
    (q := ⟨edgeOf A t 1 1⟩)
    (by rw [edgeOf_self]; exact (IsMarked.π₀_levelMap_eq _ hv).symm)
  obtain ⟨u₀₂⟩ := HoPoint.nonempty_iso_of_π₀_eq (hZ := hA.segal 1) (p := ⟨_⟩) (q := ⟨_⟩) ht₁
  let α : hA.Cell (edgeOf A t 0 1) (edgeOf A t 1 1) := (u₀₁ ≪≫ ψ.symm ≪≫ u₁₁).hom
  let β := hA.hcomp (ω := t) (i := 0) (j := 1) (k := 2) (i' := 1) (j' := 1) (k' := 2)
    (by decide) (by decide) (by decide) (by decide) α (𝟙 _)
  have : IsIso α := Iso.isIso_hom _
  have hβ : IsIso β := ⟨hA.hcomp (ω := t) (i := 1) (j := 1) (k := 2) (i' := 0) (j' := 1) (k' := 2)
    (by decide) (by decide) (by decide) (by decide) (inv α) (𝟙 _),
    by rw [hA.hcomp_comp, IsIso.hom_inv_id, Category.id_comp, hA.hcomp_id],
    by rw [hA.hcomp_comp, IsIso.inv_hom_id, Category.id_comp, hA.hcomp_id]⟩
  let ψ' := u₀₂.symm ≪≫ @asIso _ _ _ _ β hβ
  -- the triangle over it
  obtain ⟨T, hT₂, hT₀⟩ := h.markedQ.exists_two e (mapPoint Δ (edgeOf A t 1 2))
    (IsMarked.mark_eq_of_π₀_eq σQ (by
      rw [startOf, levelMap_mapPoint, (IsPinned.levelMap_edge_vertex t (by decide)).1]
      exact he.trans (π₀_mapPoint_eq Δ hv).symm))
  have hpT : SSet.π₀.mk (mapPoint p T) = SSet.π₀.mk t := by
    refine h.markedA.π₀_eq_two ?_ ?_
    · rw [edgeOf_map]
      exact (π₀_mapPoint_eq p hT₂).trans ht₂.symm
    · rw [edgeOf_map]
      exact (π₀_mapPoint_eq p hT₀).trans (congrArg SSet.π₀.mk (h.mapPoint_diag _))
  obtain ⟨d, hd, -⟩ := exists_point_of_cover ((h.fibre (op ⦋1⦌)).segal_total.kanComplex_obj)
    (fun _ => kanComplex_stdSimplex_zero) ((h.fibre (op ⦋1⦌)).segal_base.kanComplex_obj)
    (h.fibre (op ⦋1⦌)).isHomotopyPullback (edgeOf Q T 0 2)
    (SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{u}))) (by
      rw [basePoint_app_zero, ← ht₁]
      refine (congrArg SSet.π₀.mk ?_).trans (IsMarked.π₀_levelMap_eq _ hpT)
      exact (IsPinned.mapPoint_edgeOf p T 0 2))
  refine ⟨d, ?_⟩
  obtain ⟨w₀⟩ := HoPoint.nonempty_iso_of_π₀_eq (hZ := hQ.segal 1) (p := ⟨_⟩) (q := ⟨_⟩) hT₂.symm
  obtain ⟨w₁⟩ := HoPoint.nonempty_iso_of_π₀_eq (hZ := hQ.segal 1) (p := ⟨edgeOf Q T 1 1⟩)
    (q := ⟨mapPoint Δ (pointSimplex 1 x)⟩) (by
      rw [edgeOf_self, ← levelMap_mapPoint]
      refine IsMarked.π₀_levelMap_eq _ (Eq.trans ?_ he)
      rw [← (IsPinned.levelMap_edge_vertex T (i := 0) (j := 1) (by decide)).2]
      exact IsMarked.π₀_levelMap_eq _ hT₂)
  obtain ⟨w₂⟩ := HoPoint.nonempty_iso_of_π₀_eq (hZ := hQ.segal 1) (p := ⟨_⟩) (q := ⟨_⟩) hT₀.symm
  obtain ⟨w₃⟩ := HoPoint.nonempty_iso_of_π₀_eq (hZ := hQ.segal 1) (p := ⟨edgeOf Q T 0 2⟩)
    (q := ⟨mapPoint j d⟩) hd.symm
  let μ : hQ.Cell (edgeOf Q T 1 1) (edgeOf Q T 1 2) :=
    (w₁ ≪≫ (HoPoint.map (hZ' := hQ.segal 1) (Δ.app (op ⦋1⦌))).mapIso ψ' ≪≫ w₂).hom
  have : IsIso μ := Iso.isIso_hom _
  let ν := hQ.hcomp (ω := T) (i := 0) (j := 1) (k := 1) (i' := 0) (j' := 1) (k' := 2)
    (by decide) (by decide) (by decide) (by decide) (𝟙 _) μ
  have hν : IsIso ν := ⟨hQ.hcomp (ω := T) (i := 0) (j := 1) (k := 2) (i' := 0) (j' := 1) (k' := 1)
    (by decide) (by decide) (by decide) (by decide) (𝟙 _) (inv μ),
    by rw [hQ.hcomp_comp, IsIso.hom_inv_id, Category.id_comp, hQ.hcomp_id],
    by rw [hQ.hcomp_comp, IsIso.inv_hom_id, Category.id_comp, hQ.hcomp_id]⟩
  exact ⟨w₀ ≪≫ @asIso _ _ _ _ ν hν ≪≫ w₃⟩

end IsBasedFibre

end HigherCat.Bridge
