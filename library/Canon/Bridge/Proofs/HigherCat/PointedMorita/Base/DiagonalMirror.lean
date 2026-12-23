import Canon.Bridge.Proofs.HigherCat.PointedMorita.Base.DiagonalInvariance

/-!
# Adjoints on both sides over a diagonal

A map `φ` to a bisimplicial space from another one read backwards carries cells to cells and
reverses horizontal composites, so it carries a unit and a counit with the triangle identities to
such data with the two adjoints exchanged.  Hence, for a map with a section commuting with
identifications of the two spaces with themselves read backwards, left adjoints for the edges with
degenerate image and an end on the diagonal give adjoints on both sides.

## Main definitions and results

* `HigherCat.Bridge.IsPinned.exists_isTriangleData_antiMap`
* `HigherCat.Bridge.HasLeftAdjointsOverDiagonal`
* `HigherCat.Bridge.HasLeftAdjointsOverDiagonal.hasDiagonalAdjoints`
-/

universe u

open CategoryTheory Simplicial Opposite

namespace HigherCat.Bridge

variable {W W' : SimplicialObject (SimplicialObject SSet.{u})} (φ : reverseFirst.obj W ⟶ W')

/-- The image of a point under a map from a bisimplicial space read backwards. -/
abbrev antiPoint {a : ℕ} (x : levelPoint W a) : levelPoint W' a :=
  mapPoint (W := reverseFirst.obj W) φ x

/-- Operators read backwards commute with such images. -/
theorem levelMap_antiPoint {a c : ℕ} (θ : ⦋c⦌ ⟶ ⦋a⦌) (x : levelPoint W a) :
    levelMap θ (antiPoint φ x) = antiPoint φ (levelMap (SimplexCategory.rev.map θ) x) :=
  levelMap_mapPoint (W := reverseFirst.obj W) φ θ x

namespace IsPinned

variable (hW : IsPinned W) (hW' : IsPinned W')

/-- The name of the image of an edge. -/
theorem antiPoint_edgeOf {N : ℕ} (ω : levelPoint W N) {i j : Fin (N + 1)} (h : i ≤ j) :
    antiPoint φ (edgeOf W ω j.rev i.rev) = edgeOf W' (antiPoint φ ω) i j :=
  (congrArg (antiPoint φ) (edgeOf_reverseFirst ω h).symm).trans
    (mapPoint_edgeOf (W := reverseFirst.obj W) φ ω i j)

/-- The name of the image of a triangle. -/
theorem antiPoint_triangleOf {N : ℕ} (ω : levelPoint W N) {i j k : Fin (N + 1)} (h : i ≤ j)
    (h' : j ≤ k) : antiPoint φ (triangleOf W ω k.rev j.rev i.rev) =
      triangleOf W' (antiPoint φ ω) i j k :=
  (congrArg (antiPoint φ) (triangleOf_reverseFirst ω h h').symm).trans
    (mapPoint_triangleOf (W := reverseFirst.obj W) φ ω i j k)

/-- The image of a cell, between given names of the images of its ends. -/
noncomputable def antiCell {a : ℕ} {x y : levelPoint W a} {x' y' : levelPoint W' a}
    (hx : antiPoint φ x = x') (hy : antiPoint φ y = y') (f : hW.Cell x y) : hW'.Cell x' y' := by
  subst hx hy
  exact (HoPoint.map (hZ := hW.segal a) (hZ' := hW'.segal a) (φ.app (op ⦋a⦌))).map f

variable {a c : ℕ} {x y z : levelPoint W a} {x' y' z' : levelPoint W' a}
  {hx : antiPoint φ x = x'} {hy : antiPoint φ y = y'} {hz : antiPoint φ z = z'}

/-- The arrow of the image of a cell is the image of its arrow. -/
theorem arrow_antiCell (f : hW.Cell x y) :
    HoPoint.arrow (antiCell φ hW hW' hx hy f) = (HoPoint.arrow f).map (φ.app (op ⦋a⦌)) := by
  subst hx hy
  rfl

/-- Images of composites are composites of images. -/
theorem antiCell_comp (f : hW.Cell x y) (g : hW.Cell y z) :
    antiCell φ hW hW' hx hz (f ≫ g) =
      antiCell φ hW hW' hx hy f ≫ antiCell φ hW hW' hy hz g := by
  subst hx hy hz
  exact (HoPoint.map (hZ := hW.segal a) (hZ' := hW'.segal a) (φ.app (op ⦋a⦌))).map_comp f g

/-- Images of identities are identities. -/
theorem antiCell_id : antiCell φ hW hW' hx hx (𝟙 (⟨x⟩ : HoPoint (hW.segal a))) = 𝟙 _ := by
  subst hx
  exact (HoPoint.map (hZ := hW.segal a) (hZ' := hW'.segal a) (φ.app (op ⦋a⦌))).map_id _

/-- Images of invertible cells are invertible. -/
theorem isIso_antiCell (f : hW.Cell x y) [IsIso f] : IsIso (antiCell φ hW hW' hx hy f) :=
  ⟨antiCell φ hW hW' hy hx (inv f),
    by rw [← antiCell_comp, IsIso.hom_inv_id, antiCell_id],
    by rw [← antiCell_comp, IsIso.inv_hom_id, antiCell_id]⟩

/-- Images of inverses are inverses of images. -/
theorem inv_antiCell (f : hW.Cell x y) [IsIso f] [IsIso (antiCell φ hW hW' hx hy f)] :
    inv (antiCell φ hW hW' hx hy f) = antiCell φ hW hW' hy hx (inv f) := by
  refine (IsIso.eq_inv_of_hom_inv_id ?_).symm
  rw [← antiCell_comp, IsIso.hom_inv_id, antiCell_id]

/-- Images commute with faces, read backwards. -/
theorem antiCell_face (θ : ⦋c⦌ ⟶ ⦋a⦌) {x₁ y₁ : levelPoint W c} {x₁' y₁' : levelPoint W' c}
    (h₁ : levelMap (SimplexCategory.rev.map θ) x = x₁)
    (h₂ : levelMap (SimplexCategory.rev.map θ) y = y₁) (k₁ : antiPoint φ x₁ = x₁')
    (k₂ : antiPoint φ y₁ = y₁') (l₁ : levelMap θ x' = x₁') (l₂ : levelMap θ y' = y₁')
    (f : hW.Cell x y) :
    antiCell φ hW hW' k₁ k₂ (hW.face (SimplexCategory.rev.map θ) h₁ h₂ f) =
      hW'.face θ l₁ l₂ (antiCell φ hW hW' hx hy f) := by
  apply HoPoint.arrow_injective
  rw [arrow_antiCell, arrow_face, arrow_face, arrow_antiCell]
  exact (HoArrow.map_map _ _ _).trans
    ((congrArg (HoArrow.map · (HoPoint.arrow f)) (φ.naturality θ.op)).trans
      (HoArrow.map_map _ _ _).symm)

section Simplex

variable {N : ℕ} {ω : levelPoint W N} {i j k i' j' k' : Fin (N + 1)}

/-- The image of a horizontal composite is that of the images in the opposite order. -/
theorem antiCell_hcomp (hij : i ≤ j) (hjk : j ≤ k) (hij' : i' ≤ j') (hjk' : j' ≤ k')
    (α : hW.Cell (edgeOf W ω k.rev j.rev) (edgeOf W ω k'.rev j'.rev))
    (β : hW.Cell (edgeOf W ω j.rev i.rev) (edgeOf W ω j'.rev i'.rev)) :
    antiCell φ hW hW' (antiPoint_edgeOf φ ω (hij.trans hjk))
        (antiPoint_edgeOf φ ω (hij'.trans hjk'))
        (hW.hcomp (Fin.rev_le_rev.2 hjk) (Fin.rev_le_rev.2 hij) (Fin.rev_le_rev.2 hjk')
          (Fin.rev_le_rev.2 hij') α β) =
      hW'.hcomp hij hjk hij' hjk'
        (antiCell φ hW hW' (antiPoint_edgeOf φ ω hij) (antiPoint_edgeOf φ ω hij') β)
        (antiCell φ hW hW' (antiPoint_edgeOf φ ω hjk) (antiPoint_edgeOf φ ω hjk') α) := by
  let T := hW.fillTriangle (Fin.rev_le_rev.2 hjk) (Fin.rev_le_rev.2 hij) (Fin.rev_le_rev.2 hjk')
    (Fin.rev_le_rev.2 hij') α β
  have hT := hW.face_fillTriangle (hij := Fin.rev_le_rev.2 hjk) (hjk := Fin.rev_le_rev.2 hij)
    (hij' := Fin.rev_le_rev.2 hjk') (hjk' := Fin.rev_le_rev.2 hij') (α := α) (β := β)
  have r : ∀ {t : Fin 3}, SimplexCategory.rev.map (SimplexCategory.δ t) =
      SimplexCategory.δ t.rev := fun {t} ↦ SimplexCategory.rev_map_δ t
  have key : ∀ {θ θ' : ⦋1⦌ ⟶ ⦋2⦌} (_ : SimplexCategory.rev.map θ = θ')
      {x₁ y₁ : levelPoint W 1} {x₁' y₁' : levelPoint W' 1}
      (h₁ : levelMap θ' (triangleOf W ω k.rev j.rev i.rev) = x₁)
      (h₂ : levelMap θ' (triangleOf W ω k'.rev j'.rev i'.rev) = y₁)
      (k₁ : antiPoint φ x₁ = x₁') (k₂ : antiPoint φ y₁ = y₁')
      (l₁ : levelMap θ (triangleOf W' (antiPoint φ ω) i j k) = x₁')
      (l₂ : levelMap θ (triangleOf W' (antiPoint φ ω) i' j' k') = y₁'),
      antiCell φ hW hW' k₁ k₂ (hW.face θ' h₁ h₂ T) =
        hW'.face θ l₁ l₂ (antiCell φ hW hW' (antiPoint_triangleOf φ ω hij hjk)
          (antiPoint_triangleOf φ ω hij' hjk') T) := by
    rintro θ _ rfl _ _ _ _ h₁ h₂ k₁ k₂ l₁ l₂
    exact antiCell_face φ hW hW' θ h₁ h₂ k₁ k₂ l₁ l₂ T
  rw [hW'.hcomp_eq_face (antiCell φ hW hW' (antiPoint_triangleOf φ ω hij hjk)
    (antiPoint_triangleOf φ ω hij' hjk') T)]
  · exact key (r (t := 1)) _ _ _ _ _ _
  · exact (key (r (t := 2)) _ _ _ _ _ _).symm.trans (congrArg _ hT.2)
  · exact (key (r (t := 0)) _ _ _ _ _ _).symm.trans (congrArg _ hT.1)

/-- The image of a degenerate cell is degenerate. -/
theorem antiCell_degenerateCell
    (κ : hW.Cell (levelMap (SimplexCategory.const ⦋0⦌ ⦋N⦌ i.rev) ω)
      (levelMap (SimplexCategory.const ⦋0⦌ ⦋N⦌ i'.rev) ω))
    (κ' : hW'.Cell (levelMap (SimplexCategory.const ⦋0⦌ ⦋N⦌ i) (antiPoint φ ω))
      (levelMap (SimplexCategory.const ⦋0⦌ ⦋N⦌ i') (antiPoint φ ω))) :
    antiCell φ hW hW' (antiPoint_edgeOf φ ω le_rfl) (antiPoint_edgeOf φ ω le_rfl)
        (hW.degenerateCell i.rev i'.rev κ) = hW'.degenerateCell i i' κ' := by
  have hv : ∀ l : Fin (N + 1), antiPoint φ (levelMap (SimplexCategory.const ⦋0⦌ ⦋N⦌ l.rev) ω) =
      levelMap (SimplexCategory.const ⦋0⦌ ⦋N⦌ l) (antiPoint φ ω) := fun l ↦
    ((levelMap_antiPoint φ (SimplexCategory.const ⦋0⦌ ⦋N⦌ l) ω).trans
      (congrArg (fun θ ↦ antiPoint φ (levelMap θ ω))
        (SimplexCategory.Hom.ext (SimplexCategory.rev.map (SimplexCategory.const ⦋0⦌ ⦋N⦌ l))
          (SimplexCategory.const ⦋0⦌ ⦋N⦌ l.rev)
          (OrderHom.ext _ _ (funext fun _ ↦ rfl))))).symm
  rw [hW'.cell_zero_eq κ' (antiCell φ hW hW' (hv i) (hv i') κ)]
  apply HoPoint.arrow_injective
  rw [arrow_antiCell, arrow_degenerateCell, arrow_degenerateCell, arrow_antiCell]
  refine (HoArrow.map_map _ _ _).trans ((congrArg (HoArrow.map · (HoPoint.arrow κ)) ?_).trans
    (HoArrow.map_map _ _ _).symm)
  refine Eq.trans ?_ (φ.naturality (SimplexCategory.σ (0 : Fin 1)).op)
  exact congrArg (fun θ : ⦋1⦌ ⟶ ⦋0⦌ ↦ W.map θ.op ≫ φ.app (op ⦋1⦌)) (Subsingleton.elim _ _)

end Simplex

section Four

variable {ω : levelPoint W 4} {A : hW.Cell (edgeOf W ω 1 2) (edgeOf W ω 3 4)}
  {B : hW.Cell (edgeOf W ω 0 1) (edgeOf W ω 2 3)} [IsIso A] [IsIso B]
  {η : hW.Cell (edgeOf W ω 1 1) (edgeOf W ω 1 3)} {ε : hW.Cell (edgeOf W ω 0 2) (edgeOf W ω 2 2)}

/-- **A unit and a counit with the triangle identities read backwards** are such for the two
adjoints exchanged. -/
theorem exists_isTriangleData_antiMap (h : hW.IsTriangleData A B η ε) :
    ∃ (A' : hW'.Cell (edgeOf W' (antiPoint φ ω) 1 2) (edgeOf W' (antiPoint φ ω) 3 4))
      (B' : hW'.Cell (edgeOf W' (antiPoint φ ω) 0 1) (edgeOf W' (antiPoint φ ω) 2 3))
      (_ : IsIso A') (_ : IsIso B')
      (η' : hW'.Cell (edgeOf W' (antiPoint φ ω) 1 1) (edgeOf W' (antiPoint φ ω) 1 3))
      (ε' : hW'.Cell (edgeOf W' (antiPoint φ ω) 0 2) (edgeOf W' (antiPoint φ ω) 2 2)),
      hW'.IsTriangleData A' B' η' ε' := by
  have e {i j : Fin 5} (hij : i ≤ j) := antiPoint_edgeOf φ ω hij
  let A' : hW'.Cell (edgeOf W' (antiPoint φ ω) 1 2) (edgeOf W' (antiPoint φ ω) 3 4) :=
    antiCell φ hW hW' (e (i := 1) (j := 2) (by decide)) (e (i := 3) (j := 4) (by decide)) (inv B)
  let B' : hW'.Cell (edgeOf W' (antiPoint φ ω) 0 1) (edgeOf W' (antiPoint φ ω) 2 3) :=
    antiCell φ hW hW' (e (i := 0) (j := 1) (by decide)) (e (i := 2) (j := 3) (by decide)) (inv A)
  have hA' : IsIso A' := isIso_antiCell φ hW hW' _
  have hB' : IsIso B' := isIso_antiCell φ hW hW' _
  let S₁ := hW.sourceCell (ω := ω) (i := 3) (j := 4) (i' := 1) (j' := 2) (by decide) (by decide)
    (inv A)
  let η' : hW'.Cell (edgeOf W' (antiPoint φ ω) 1 1) (edgeOf W' (antiPoint φ ω) 1 3) :=
    antiCell φ hW hW' (e (i := 1) (j := 1) le_rfl) (e (i := 1) (j := 3) (by decide)) (S₁ ≫ η)
  let ε' : hW'.Cell (edgeOf W' (antiPoint φ ω) 0 2) (edgeOf W' (antiPoint φ ω) 2 2) :=
    antiCell φ hW hW' (e (i := 0) (j := 2) (by decide)) (e (i := 2) (j := 2) le_rfl)
      (hW.copyCounit A B ε)
  have hL : hW.leftZigzag A B η ε = inv A := (IsIso.inv_eq_of_hom_inv_id h.left).symm
  have hR : hW'.rightZigzag η' ε' = B' := by
    have h₁ := antiCell_hcomp φ hW hW' (ω := ω) (i := 0) (j := 1) (k := 1) (i' := 0) (j' := 1)
      (k' := 3) (by decide) (by decide) (by decide) (by decide) (S₁ ≫ η) (𝟙 _)
    have h₂ := antiCell_hcomp φ hW hW' (ω := ω) (i := 0) (j := 2) (k := 3) (i' := 2) (j' := 2)
      (k' := 3) (by decide) (by decide) (by decide) (by decide) (𝟙 _) (hW.copyCounit A B ε)
    rw [antiCell_id] at h₁ h₂
    refine (congrArg₂ (· ≫ ·) h₁.symm h₂.symm).trans ((antiCell_comp φ hW hW' _ _).symm.trans ?_)
    exact congrArg (antiCell φ hW hW' _ _) hL
  refine ⟨A', B', hA', hB', η', ε', ?_, hR⟩
  -- the inverses of the identifications
  have iA : inv A' = antiCell φ hW hW' (e (i := 3) (j := 4) (by decide))
      (e (i := 1) (j := 2) (by decide)) B :=
    (inv_antiCell φ hW hW' (inv B)).trans (congrArg _ (IsIso.inv_inv))
  have iB : inv B' = antiCell φ hW hW' (e (i := 2) (j := 3) (by decide))
      (e (i := 0) (j := 1) (by decide)) A :=
    (inv_antiCell φ hW hW' (inv A)).trans (congrArg _ (IsIso.inv_inv))
  have hε : hW'.copyCounit A' B' ε' = antiCell φ hW hW' (e (i := 2) (j := 4) (by decide))
      (e (i := 2) (j := 2) le_rfl) ε := by
    have hs : hW.hcomp (ω := ω) (i := 0) (j := 1) (k := 2) (i' := 2) (j' := 3) (k' := 4)
        (by decide) (by decide) (by decide) (by decide) B A ≫ hW.copyCounit A B ε = ε := by
      rw [copyCounit, ← Category.assoc, hW.hcomp_comp, IsIso.hom_inv_id, IsIso.hom_inv_id,
        hW.hcomp_id, Category.id_comp]
    have h₁ := antiCell_hcomp φ hW hW' (ω := ω) (i := 2) (j := 3) (k := 4) (i' := 0) (j' := 1)
      (k' := 2) (by decide) (by decide) (by decide) (by decide) B A
    rw [copyCounit, iA, iB]
    refine (congrArg (· ≫ ε') h₁.symm).trans ((antiCell_comp φ hW hW' _ _).symm.trans ?_)
    exact congrArg (antiCell φ hW hW' _ _) hs
  have hη : hW'.sourceCell (ω := antiPoint φ ω) (i := 3) (j := 4) (i' := 1) (j' := 2) (by decide)
      (by decide) (inv A') ≫ η' =
      antiCell φ hW hW' (e (i := 3) (j := 3) le_rfl) (e (i := 1) (j := 3) (by decide)) η := by
    have hs : hW.sourceCell (ω := ω) (i := 1) (j := 2) (i' := 3) (j' := 4) (by decide)
        (by decide) A ≫ S₁ ≫ η = η := by
      rw [← Category.assoc, sourceCell]
      exact (congrArg (· ≫ η) (hW.degenerateCell_comp 1 3 _ _)).trans (Category.id_comp η)
    rw [sourceCell, ← antiCell_degenerateCell φ hW hW' (ω := ω) (i := 3) (i' := 1)
      (hW.face _ (levelMap_edge_vertex ω (i := 1) (j := 2) (by decide)).1
        (levelMap_edge_vertex ω (i := 3) (j := 4) (by decide)).1 A)]
    refine (antiCell_comp φ hW hW' _ _).symm.trans ?_
    exact congrArg (antiCell φ hW hW' _ _) hs
  have h₁ := antiCell_hcomp φ hW hW' (ω := ω) (i := 3) (j := 3) (k := 4) (i' := 1) (j' := 3)
    (k' := 4) (by decide) (by decide) (by decide) (by decide) (𝟙 _) η
  have h₂ := antiCell_hcomp φ hW hW' (ω := ω) (i := 1) (j := 2) (k := 4) (i' := 1) (j' := 2)
    (k' := 2) (by decide) (by decide) (by decide) (by decide) ε (𝟙 _)
  rw [antiCell_id] at h₁ h₂
  rw [leftZigzag, hη, hε]
  refine (congrArg (A' ≫ ·) ((congrArg₂ (· ≫ ·) h₁.symm h₂.symm).trans
    (antiCell_comp φ hW hW' _ _).symm)).trans ?_
  refine (congrArg (A' ≫ ·) (congrArg (antiCell φ hW hW' _ _) h.right)).trans ?_
  exact (antiCell_comp φ hW hW' _ _).symm.trans
    ((congrArg (antiCell φ hW hW' _ _) (IsIso.inv_hom_id B)).trans (antiCell_id φ hW hW'))

end Four

end IsPinned

variable {X Y : SimplicialObject (SimplicialObject SSet.{u})}

/-- Pinned edges with degenerate image and an end on the diagonal have left adjoints with
degenerate image. -/
def HasLeftAdjointsOverDiagonal (s : Y ⟶ X) (Δ : X ⟶ Y) : Prop :=
  ∀ (h : IsPinned (pinned Y)) (q : levelPoint (pinned Y) 1),
    IsFreeDegenerate (mapPoint s (mapPoint (pinnedι Y) q)) →
    (∃ (k : Fin 2) (w : levelPoint X 0), SSet.π₀.mk (levelMap (SimplexCategory.δ k)
      (mapPoint (pinnedι Y) q)) = SSet.π₀.mk (mapPoint Δ w)) →
    ∃ (ω : levelPoint (pinned Y) 4)
      (a : h.Cell (edgeOf (pinned Y) ω 1 2) (edgeOf (pinned Y) ω 3 4))
      (b : h.Cell (edgeOf (pinned Y) ω 0 1) (edgeOf (pinned Y) ω 2 3)) (_ : IsIso a) (_ : IsIso b)
      (η : h.Cell (edgeOf (pinned Y) ω 1 1) (edgeOf (pinned Y) ω 1 3))
      (ε : h.Cell (edgeOf (pinned Y) ω 0 2) (edgeOf (pinned Y) ω 2 2)),
      h.IsTriangleData a b η ε ∧ SSet.π₀.mk (edgeOf (pinned Y) ω 2 3) = SSet.π₀.mk q ∧
        IsFreeDegenerate (mapPoint s (mapPoint (pinnedι Y) (edgeOf (pinned Y) ω 1 2)))

/-- Degenerate edges up to paths read backwards are such edges. -/
theorem isFreeDegenerate_reverseFirst_iff {f : levelPoint Y 1} :
    IsFreeDegenerate (Y := reverseFirst.obj Y) f ↔ IsFreeDegenerate f := by
  have e : ∀ z : levelPoint Y 0, pointSimplex (W := reverseFirst.obj Y) 1 z = pointSimplex 1 z :=
    fun z ↦ congrArg (levelMap · z) (Subsingleton.elim _ _)
  exact ⟨fun ⟨z, hz⟩ ↦ ⟨z, hz.trans (congrArg SSet.π₀.mk (e z))⟩,
    fun ⟨z, hz⟩ ↦ ⟨z, hz.trans (congrArg SSet.π₀.mk (e z).symm)⟩⟩

variable {s : Y ⟶ X} {Δ : X ⟶ Y}

/-- **Left adjoints over a diagonal give adjoints on both sides**, for spaces isomorphic to
themselves read backwards compatibly with the map and its section. -/
theorem HasLeftAdjointsOverDiagonal.hasDiagonalAdjoints (H : HasLeftAdjointsOverDiagonal s Δ)
    (eY : reverseFirst.obj Y ≅ Y) (eX : reverseFirst.obj X ≅ X)
    (hs : reverseFirst.map s ≫ eX.hom = eY.hom ≫ s)
    (hΔ : reverseFirst.map Δ ≫ eY.hom = eX.hom ≫ Δ) : HasDiagonalAdjoints s Δ := by
  intro h q hq ho
  obtain ⟨w, hw⟩ := ho
  refine ⟨?_, H h q hq ⟨1, w, hw⟩⟩
  let E := pinnedReverseIso eY
  have hs' : eY.inv ≫ reverseFirst.map s = s ≫ eX.inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, ← hs, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  have hΔ' : eX.inv ≫ reverseFirst.map Δ = Δ ≫ eY.inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, ← hΔ, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  have hι : E.inv ≫ reverseFirst.map (pinnedι Y) = pinnedι Y ≫ eY.inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, pinnedReverseIso_hom_comp_pinnedι, Category.assoc,
      Iso.hom_inv_id, Category.comp_id]
  -- the preimage of the edge
  let q' : levelPoint (pinned Y) 1 := mapPoint E.inv q
  have hq' : IsFreeDegenerate (mapPoint s (mapPoint (pinnedι Y) q')) := by
    refine isFreeDegenerate_reverseFirst_iff.1 ?_
    show IsFreeDegenerate (mapPoint (E.inv ≫ reverseFirst.map (pinnedι Y) ≫ reverseFirst.map s) q)
    rw [reassoc_of% hι, hs']
    exact hq.map eX.inv
  have ho' : ∃ (k : Fin 2) (w : levelPoint X 0), SSet.π₀.mk (levelMap (SimplexCategory.δ k)
      (mapPoint (pinnedι Y) q')) = SSet.π₀.mk (mapPoint Δ w) := by
    refine ⟨0, mapPoint eX.inv w, ?_⟩
    have e₁ : mapPoint (pinnedι Y) q' = mapPoint eY.inv (mapPoint (pinnedι Y) q) := by
      show mapPoint (E.inv ≫ reverseFirst.map (pinnedι Y)) q = _
      rw [hι]
      rfl
    have e₂ : mapPoint Δ (mapPoint eX.inv w : levelPoint X 0) = mapPoint eY.inv (mapPoint Δ w) := by
      show mapPoint (eX.inv ≫ reverseFirst.map Δ) w = _
      rw [hΔ']
      rfl
    have e₃ : levelMap (W := Y) (SimplexCategory.δ (0 : Fin 2))
        (mapPoint eY.inv (mapPoint (pinnedι Y) q)) =
          mapPoint eY.inv (levelMap (SimplexCategory.δ (1 : Fin 2)) (mapPoint (pinnedι Y) q)) := by
      refine (congrArg (levelMap (W := Y) · _)
        (SimplexCategory.rev_map_δ (1 : Fin 2)).symm).trans ?_
      exact levelMap_mapPoint (W' := reverseFirst.obj Y) eY.inv (SimplexCategory.δ (1 : Fin 2))
        (mapPoint (pinnedι Y) q)
    rw [e₁, e₃, e₂]
    exact (SSet.mapπ₀_mk _ _).symm.trans
      ((congrArg (SSet.mapπ₀ ((eY.inv.app (op ⦋0⦌)).app (op ⦋0⦌))) hw).trans (SSet.mapπ₀_mk _ _))
  obtain ⟨ω, a, b, _, _, η, ε, hd, hω, hf⟩ := H h q' hq' ho'
  obtain ⟨a', b', ia, ib, η', ε', hd'⟩ := IsPinned.exists_isTriangleData_antiMap E.hom h h hd
  refine ⟨antiPoint E.hom ω, a', b', ia, ib, η', ε', hd', ?_, ?_⟩
  · rw [← IsPinned.antiPoint_edgeOf E.hom ω (i := 1) (j := 2) (by decide)]
    refine Eq.trans ?_ (congrArg SSet.π₀.mk (?_ : antiPoint E.hom q' = q))
    · exact (SSet.mapπ₀_mk _ _).symm.trans ((congrArg
        (SSet.mapπ₀ ((E.hom.app (op ⦋1⦌)).app (op ⦋0⦌))) hω).trans (SSet.mapπ₀_mk _ _))
    · show mapPoint (E.inv ≫ E.hom) q = q
      rw [Iso.inv_hom_id]
      rfl
  · rw [← IsPinned.antiPoint_edgeOf E.hom ω (i := 2) (j := 3) (by decide)]
    show IsFreeDegenerate (mapPoint ((E.hom ≫ pinnedι Y) ≫ s) (edgeOf (pinned Y) ω 1 2))
    rw [pinnedReverseIso_hom_comp_pinnedι, Category.assoc, ← hs]
    exact (isFreeDegenerate_reverseFirst_iff.2 hf).map eX.hom

end HigherCat.Bridge
