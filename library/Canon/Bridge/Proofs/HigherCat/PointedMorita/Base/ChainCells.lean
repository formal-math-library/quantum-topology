import Canon.Bridge.Proofs.HigherCat.PointedMorita.Base.ChainLifts
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Base.Zigzag

/-!
# Edges and triangles of cells of the pinned space

Cells of the pinned space are compared with the arrows of the given space which they cover.  An
arrow between images of edges lifts once its two ends lift, an arrow between images of triangles
with a given cell on one short side.  A cell between edges is invertible when its image is, and has
a section when its image has.  A triangle of arrows with an identity on one short side covers a
whiskering, up to invertible cells.

## Main results

* `HigherCat.Bridge.exists_edgeCell_lift`, `exists_triangle_lift_zero`, `exists_triangle_lift_two`
* `HigherCat.Bridge.isIso_of_isIso_image`, `isSplitEpi_of_image`
* `HigherCat.Bridge.exists_whisker_left`, `exists_whisker_right`
-/

universe u

open CategoryTheory Simplicial Opposite

namespace HigherCat

namespace HoArrow

variable {Z : SimplicialObject SSet.{u}} {u v v' w w' : HoArrow Z}

/-- Inverses on the two sides agree. -/
theorem eq_of_inverse (hZ : IsSegalSpace Z) {x y : (Z _⦋0⦌) _⦋0⦌}
    (h : IsComposite u v (HoArrow.id x)) (h' : IsComposite v' u (HoArrow.id y)) : v' = v := by
  obtain ⟨a, ha⟩ := HoPoint.exists_arrow_eq (hZ := hZ) u (p := ⟨x⟩) (q := ⟨y⟩)
    h.endpoints.2.1.symm h'.endpoints.2.2.symm
  obtain ⟨b, hb⟩ := HoPoint.exists_arrow_eq (hZ := hZ) v (p := ⟨y⟩) (q := ⟨x⟩)
    (h.endpoints.1.symm.trans h'.endpoints.2.2.symm) h.endpoints.2.2.symm
  obtain ⟨b', hb'⟩ := HoPoint.exists_arrow_eq (hZ := hZ) v' (p := ⟨y⟩) (q := ⟨x⟩)
    h'.endpoints.2.1.symm (h'.endpoints.1.trans h.endpoints.2.1.symm)
  rw [← ha, ← hb, ← HoPoint.arrow_id (hZ := hZ) ⟨x⟩, HoPoint.isComposite_arrow_iff] at h
  rw [← ha, ← hb', ← HoPoint.arrow_id (hZ := hZ) ⟨y⟩, HoPoint.isComposite_arrow_iff] at h'
  rw [← hb, ← hb', ← Category.comp_id b', ← h, reassoc_of% h']

/-- Composites are unique. -/
theorem IsComposite.unique (hZ : IsSegalSpace Z) (h : IsComposite u v w)
    (h' : IsComposite u v w') : w = w' := by
  obtain ⟨a, ha⟩ := HoPoint.exists_arrow_eq (hZ := hZ) u (p := ⟨u.src⟩) (q := ⟨u.tgt⟩) rfl rfl
  obtain ⟨b, hb⟩ := HoPoint.exists_arrow_eq (hZ := hZ) v (p := ⟨u.tgt⟩) (q := ⟨v.tgt⟩)
    h.endpoints.1.symm rfl
  obtain ⟨c, hc⟩ := HoPoint.exists_arrow_eq (hZ := hZ) w (p := ⟨u.src⟩) (q := ⟨v.tgt⟩)
    h.endpoints.2.1 h.endpoints.2.2
  obtain ⟨c', hc'⟩ := HoPoint.exists_arrow_eq (hZ := hZ) w' (p := ⟨u.src⟩) (q := ⟨v.tgt⟩)
    h'.endpoints.2.1 h'.endpoints.2.2
  rw [← ha, ← hb, ← hc, HoPoint.isComposite_arrow_iff] at h
  rw [← ha, ← hb, ← hc', HoPoint.isComposite_arrow_iff] at h'
  rw [← hc, ← hc', ← h, h']

end HoArrow

namespace Bridge

variable {Y : SimplicialObject (SimplicialObject SSet.{u})} {n m : ℕ}

section Image

variable {hZ : IsSegalSpace ((pinned Y) _⦋n⦌)} {p q r : HoPoint hZ}

/-- The arrow of the given space covered by an arrow of the pinned space. -/
noncomputable abbrev pinnedImage (f : p ⟶ q) : HoArrow (Y _⦋n⦌) :=
  (HoPoint.arrow f).map ((pinnedι Y).app (op ⦋n⦌))

/-- The image of an identity is the identity. -/
theorem pinnedImage_id (p : HoPoint hZ) :
    pinnedImage (𝟙 p) = HoArrow.id (mapPoint (pinnedι Y) p.point) :=
  (congrArg (HoArrow.map _) (HoPoint.arrow_id _)).trans (HoArrow.map_id_arrow _ _)

/-- The image of a composite is a composite of the images. -/
theorem isComposite_pinnedImage (f : p ⟶ q) (g : q ⟶ r) :
    HoArrow.IsComposite (pinnedImage f) (pinnedImage g) (pinnedImage (f ≫ g)) :=
  (HoPoint.isComposite_arrow f g).map _

/-- The image of a composite is the composite of the images. -/
theorem pinnedImage_comp_eq (hY : IsSegalSpace (Y _⦋n⦌)) (f : p ⟶ q) (g : q ⟶ r)
    {u v w : HoArrow (Y _⦋n⦌)} (hf : pinnedImage f = u) (hg : pinnedImage g = v)
    (h : HoArrow.IsComposite u v w) : pinnedImage (f ≫ g) = w := by
  subst hf hg
  exact HoArrow.IsComposite.unique hY (isComposite_pinnedImage f g) h

/-- The image of an inverse is an inverse of the image. -/
theorem isComposite_pinnedImage_inv (f : p ⟶ q) [IsIso f] :
    HoArrow.IsComposite (pinnedImage f) (pinnedImage (inv f))
        (HoArrow.id (mapPoint (pinnedι Y) p.point)) ∧
      HoArrow.IsComposite (pinnedImage (inv f)) (pinnedImage f)
        (HoArrow.id (mapPoint (pinnedι Y) q.point)) := by
  refine ⟨?_, ?_⟩ <;> rw [← pinnedImage_id]
  · exact IsIso.hom_inv_id f ▸ isComposite_pinnedImage f (inv f)
  · exact IsIso.inv_hom_id f ▸ isComposite_pinnedImage (inv f) f

end Image

variable (hrows : ∀ a, IsSegalSpace (Y.obj a))
  (hcols : ∀ b, IsSegalSpace (Y ⋙ (evaluation _ _).obj b)) {s t : levelPoint (pinned Y) n}

/-- The image of a face is the face of the image. -/
theorem pinnedImage_face (θ : ⦋m⦌ ⟶ ⦋n⦌) {s₁ t₁ : levelPoint (pinned Y) m}
    (h₁ : levelMap θ s = s₁) (h₁' : levelMap θ t = t₁)
    (f : (isPinned_pinned hrows hcols).Cell s t) :
    pinnedImage ((isPinned_pinned hrows hcols).face θ h₁ h₁' f) =
      (pinnedImage f).map (Y.map θ.op) := by
  rw [pinnedImage, IsPinned.arrow_face, HoArrow.map_map_op]

/-- The image of the degenerate cell between two edges. -/
theorem pinnedImage_degenerateCell {ω : levelPoint (pinned Y) n} (i i' : Fin (n + 1))
    (κ : (isPinned_pinned hrows hcols).Cell (levelMap (SimplexCategory.const ⦋0⦌ ⦋n⦌ i) ω)
      (levelMap (SimplexCategory.const ⦋0⦌ ⦋n⦌ i') ω)) :
    pinnedImage ((isPinned_pinned hrows hcols).degenerateCell i i' κ) =
      (pinnedImage κ).map (Y.σ 0) :=
  pinnedImage_face hrows hcols _ _ _ κ

section Edges

variable {e e' : levelPoint (pinned Y) 1}

/-- An arrow between images of edges lifts once its ends lift. -/
theorem exists_edgeCell_lift (u : HoArrow (Y _⦋1⦌)) (hs : u.src = mapPoint (pinnedι Y) e)
    (ht : u.tgt = mapPoint (pinnedι Y) e') {x₀ y₀ x₁ y₁ : levelPoint (pinned Y) 0}
    (h₀ : levelMap (SimplexCategory.δ (1 : Fin 2)) e = x₀)
    (h₀' : levelMap (SimplexCategory.δ (1 : Fin 2)) e' = y₀)
    (f : (isPinned_pinned hrows hcols).Cell x₀ y₀) (hf : pinnedImage f = u.map (Y.δ 1))
    (h₁ : levelMap (SimplexCategory.δ (0 : Fin 2)) e = x₁)
    (h₁' : levelMap (SimplexCategory.δ (0 : Fin 2)) e' = y₁)
    (g : (isPinned_pinned hrows hcols).Cell x₁ y₁) (hg : pinnedImage g = u.map (Y.δ 0)) :
    ∃ w : (isPinned_pinned hrows hcols).Cell e e', pinnedImage w = u := by
  have k : SimplexCategory.const ⦋0⦌ ⦋1⦌ 1 = SimplexCategory.δ (0 : Fin 2) := by decide
  obtain ⟨w, hw, -⟩ := exists_cell_lift hrows hcols (θ := SimplexCategory.δ (1 : Fin 2)) (v := 1)
    (Function.injective_of_subsingleton (α := Fin 1) _) (by decide) (by decide) u hs ht h₀ h₀' f
    hf (k ▸ h₁) (k ▸ h₁') g (by rw [k]; exact hg)
  exact ⟨w, hw⟩

/-- A cell between edges with invertible image is invertible. -/
theorem isIso_of_isIso_image (w : (isPinned_pinned hrows hcols).Cell e e')
    (h : (pinnedImage w).IsIso) : IsIso w :=
  have := isIso_cell_zero hrows hcols ((isPinned_pinned hrows hcols).face
    (SimplexCategory.δ (1 : Fin 2)) rfl rfl w)
  isIso_of_isIso_pinnedι hrows hcols (θ := SimplexCategory.δ (1 : Fin 2)) (v := 1)
    (Function.injective_of_subsingleton (α := Fin 1) _) (by decide) (by decide) w h

/-- A cell between edges whose image has a section has a section. -/
theorem isSplitEpi_of_image (L : (isPinned_pinned hrows hcols).Cell e e') {v : HoArrow (Y _⦋1⦌)}
    (h : HoArrow.IsComposite v (pinnedImage L) (HoArrow.id (mapPoint (pinnedι Y) e'))) :
    IsSplitEpi L := by
  have hW := isPinned_pinned hrows hcols
  have hi : ∀ (θ : ⦋0⦌ ⟶ ⦋1⦌), ∃ f : hW.Cell (levelMap θ e') (levelMap θ e),
      pinnedImage f = v.map (Y.map θ.op) := fun θ => by
    have := isIso_cell_zero hrows hcols (hW.face θ rfl rfl L)
    refine ⟨inv (hW.face θ rfl rfl L), Eq.symm ?_⟩
    have h' := h.map (Y.map θ.op)
    rw [HoArrow.map_id_arrow] at h'
    exact HoArrow.eq_of_inverse (hrows _) (isComposite_pinnedImage_inv (hW.face θ rfl rfl L)).1
      (pinnedImage_face hrows hcols θ rfl rfl L ▸ h')
  obtain ⟨f, hf⟩ := hi (SimplexCategory.δ (1 : Fin 2))
  obtain ⟨g, hg⟩ := hi (SimplexCategory.δ (0 : Fin 2))
  obtain ⟨w, hw⟩ := exists_edgeCell_lift hrows hcols (e := e') (e' := e) v
    h.endpoints.2.1.symm h.endpoints.1 rfl rfl f hf rfl rfl
    g hg
  have e₁ : pinnedImage (w ≫ L) = HoArrow.id (mapPoint (pinnedι Y) e') :=
    HoArrow.IsComposite.unique (hrows _) (isComposite_pinnedImage w L) (hw.symm ▸ h)
  have := isIso_of_isIso_image hrows hcols (w ≫ L) (e₁ ▸ HoArrow.isIso_id _)
  exact IsSplitEpi.mk' ⟨inv (w ≫ L) ≫ w, by rw [Category.assoc, IsIso.inv_hom_id]⟩

end Edges

section Triangles

variable {N : ℕ} {ω : levelPoint (pinned Y) N} {i j k i' j' k' : Fin (N + 1)}

/-- The first and last vertices of a triangle of a simplex. -/
theorem levelMap_triangle_vertex (ω : levelPoint (pinned Y) N) (hij : i ≤ j) (hjk : j ≤ k) :
    levelMap (SimplexCategory.const ⦋0⦌ ⦋2⦌ 0) (triangleOf _ ω i j k) =
        levelMap (SimplexCategory.const ⦋0⦌ ⦋N⦌ i) ω ∧
      levelMap (SimplexCategory.const ⦋0⦌ ⦋2⦌ 2) (triangleOf _ ω i j k) =
        levelMap (SimplexCategory.const ⦋0⦌ ⦋N⦌ k) ω := by
  refine ⟨IsPinned.levelMap_levelMap ?_ ω, IsPinned.levelMap_levelMap ?_ ω⟩
  · ext q
    fin_cases q
    rfl
  · ext q
    fin_cases q
    simp [SimplexCategory.mkOfLeComp, sup_of_le_right hij, sup_of_le_right hjk]

/-- An arrow between images of triangles lifts with a given cell on the last side, once its first
end lifts. -/
theorem exists_triangle_lift_zero (hij : i ≤ j) (hjk : j ≤ k) (hij' : i' ≤ j') (hjk' : j' ≤ k')
    (u : HoArrow (Y _⦋2⦌)) (hs : u.src = triangleOf Y (mapPoint (pinnedι Y) ω) i j k)
    (ht : u.tgt = triangleOf Y (mapPoint (pinnedι Y) ω) i' j' k')
    (f : (isPinned_pinned hrows hcols).Cell (edgeOf _ ω j k) (edgeOf _ ω j' k'))
    (hf : pinnedImage f = u.map (Y.δ 0))
    (g : (isPinned_pinned hrows hcols).Cell (levelMap (SimplexCategory.const ⦋0⦌ ⦋N⦌ i) ω)
      (levelMap (SimplexCategory.const ⦋0⦌ ⦋N⦌ i') ω))
    (hg : pinnedImage g = u.map (Y.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 0).op)) :
    ∃ w : (isPinned_pinned hrows hcols).Cell (triangleOf _ ω i j k) (triangleOf _ ω i' j' k'),
      pinnedImage w = u ∧ (isPinned_pinned hrows hcols).face _
        (IsPinned.levelMap_δ_zero ω hij hjk) (IsPinned.levelMap_δ_zero ω hij' hjk') w = f :=
  exists_cell_lift hrows hcols (θ := SimplexCategory.δ (0 : Fin 3)) (v := 0)
    (by decide) (by decide) (by decide) u
    (hs.trans (IsPinned.mapPoint_triangleOf (pinnedι Y) ω i j k).symm)
    (ht.trans (IsPinned.mapPoint_triangleOf (pinnedι Y) ω i' j' k').symm) _ _ f hf
    (levelMap_triangle_vertex ω hij hjk).1 (levelMap_triangle_vertex ω hij' hjk').1 g hg

/-- An arrow between images of triangles lifts with a given cell on the first side, once its last
end lifts. -/
theorem exists_triangle_lift_two (hij : i ≤ j) (hjk : j ≤ k) (hij' : i' ≤ j') (hjk' : j' ≤ k')
    (u : HoArrow (Y _⦋2⦌)) (hs : u.src = triangleOf Y (mapPoint (pinnedι Y) ω) i j k)
    (ht : u.tgt = triangleOf Y (mapPoint (pinnedι Y) ω) i' j' k')
    (f : (isPinned_pinned hrows hcols).Cell (edgeOf _ ω i j) (edgeOf _ ω i' j'))
    (hf : pinnedImage f = u.map (Y.δ 2))
    (g : (isPinned_pinned hrows hcols).Cell (levelMap (SimplexCategory.const ⦋0⦌ ⦋N⦌ k) ω)
      (levelMap (SimplexCategory.const ⦋0⦌ ⦋N⦌ k') ω))
    (hg : pinnedImage g = u.map (Y.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 2).op)) :
    ∃ w : (isPinned_pinned hrows hcols).Cell (triangleOf _ ω i j k) (triangleOf _ ω i' j' k'),
      pinnedImage w = u ∧ (isPinned_pinned hrows hcols).face _
        (IsPinned.levelMap_δ_two ω i j k) (IsPinned.levelMap_δ_two ω i' j' k') w = f :=
  exists_cell_lift hrows hcols (θ := SimplexCategory.δ (2 : Fin 3)) (v := 2)
    (by decide) (by decide) (by decide) u
    (hs.trans (IsPinned.mapPoint_triangleOf (pinnedι Y) ω i j k).symm)
    (ht.trans (IsPinned.mapPoint_triangleOf (pinnedι Y) ω i' j' k').symm) _ _ f hf
    (levelMap_triangle_vertex ω hij hjk).2 (levelMap_triangle_vertex ω hij' hjk').2 g hg

/-- An arrow on the triangles with the identity on the first side and the image of `β` on the last
covers the whiskering of `β`, up to invertible cells. -/
theorem exists_whisker_left (hij : i ≤ j) (hjk : j ≤ k) (hjk' : j ≤ k')
    (β : (isPinned_pinned hrows hcols).Cell (edgeOf _ ω j k) (edgeOf _ ω j k'))
    (u : HoArrow (Y _⦋2⦌)) (hs : u.src = triangleOf Y (mapPoint (pinnedι Y) ω) i j k)
    (ht : u.tgt = triangleOf Y (mapPoint (pinnedι Y) ω) i j k')
    (h₀ : u.map (Y.δ 0) = pinnedImage β)
    (h₂ : u.map (Y.δ 2) = HoArrow.id (edgeOf Y (mapPoint (pinnedι Y) ω) i j)) :
    ∃ c, pinnedImage c = u.map (Y.δ 1) ∧
      (∃ e, IsIso e ∧ c = e ≫ (isPinned_pinned hrows hcols).hcomp (ω := ω) hij hjk hij hjk'
        (𝟙 _) β) ∧
      ∃ e, IsIso e ∧ c = (isPinned_pinned hrows hcols).hcomp (ω := ω) hij hjk hij hjk'
        (𝟙 _) β ≫ e := by
  have hW := isPinned_pinned hrows hcols
  have hg : pinnedImage (𝟙 _ : hW.Cell (levelMap (SimplexCategory.const ⦋0⦌ ⦋N⦌ i) ω) _) =
      u.map (Y.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 0).op) := by
    have e : SimplexCategory.δ (1 : Fin 2) ≫ SimplexCategory.δ (2 : Fin 3) =
        SimplexCategory.const ⦋0⦌ ⦋2⦌ 0 := by decide
    rw [pinnedImage_id, ← e, op_comp, Functor.map_comp, ← HoArrow.map_map]
    refine Eq.trans ?_ (congrArg (HoArrow.map _) h₂).symm
    rw [HoArrow.map_id_arrow]
    exact congrArg HoArrow.id ((levelMap_mapPoint (pinnedι Y) _ ω).symm.trans
      (IsPinned.levelMap_edge_vertex (mapPoint (pinnedι Y) ω) hij).1.symm)
  obtain ⟨w, hw, hw₀⟩ := exists_triangle_lift_zero hrows hcols hij hjk hij hjk' u hs ht β h₀.symm
    (𝟙 _) hg
  obtain ⟨e, he, he₂⟩ : ∃ e, IsIso e ∧ hW.face _ (IsPinned.levelMap_δ_two ω i j k)
      (IsPinned.levelMap_δ_two ω i j k') w = e := by
    refine ⟨_, isIso_of_isIso_image hrows hcols _ ?_, rfl⟩
    rw [pinnedImage_face hrows hcols, hw]
    exact (congrArg HoArrow.IsIso h₂).mpr (HoArrow.isIso_id _)
  refine ⟨hW.face _ (IsPinned.levelMap_δ_one ω hij hjk) (IsPinned.levelMap_δ_one ω hij hjk') w,
    by rw [pinnedImage_face hrows hcols, hw]; rfl, ⟨hW.hcomp hij hjk hij hjk e (𝟙 _), ?_, ?_⟩,
    hW.hcomp hij hjk' hij hjk' e (𝟙 _), ?_, ?_⟩
  · exact ⟨hW.hcomp hij hjk hij hjk (inv e) (𝟙 _), by simp [hW.hcomp_comp, hW.hcomp_id],
      by simp [hW.hcomp_comp, hW.hcomp_id]⟩
  · rw [hW.hcomp_comp, Category.comp_id, Category.id_comp, hW.hcomp_eq_face w he₂ hw₀]
  · exact ⟨hW.hcomp hij hjk' hij hjk' (inv e) (𝟙 _), by simp [hW.hcomp_comp, hW.hcomp_id],
      by simp [hW.hcomp_comp, hW.hcomp_id]⟩
  · rw [hW.hcomp_comp, Category.comp_id, Category.id_comp, hW.hcomp_eq_face w he₂ hw₀]

/-- An arrow on the triangles with the image of `α` on the first side and the identity on the last
covers the whiskering of `α`, up to invertible cells. -/
theorem exists_whisker_right (hij : i ≤ j) (hjk : j ≤ k) (hij' : i' ≤ j)
    (α : (isPinned_pinned hrows hcols).Cell (edgeOf _ ω i j) (edgeOf _ ω i' j))
    (u : HoArrow (Y _⦋2⦌)) (hs : u.src = triangleOf Y (mapPoint (pinnedι Y) ω) i j k)
    (ht : u.tgt = triangleOf Y (mapPoint (pinnedι Y) ω) i' j k)
    (h₂ : u.map (Y.δ 2) = pinnedImage α)
    (h₀ : u.map (Y.δ 0) = HoArrow.id (edgeOf Y (mapPoint (pinnedι Y) ω) j k)) :
    ∃ c, pinnedImage c = u.map (Y.δ 1) ∧
      (∃ e, IsIso e ∧ c = e ≫ (isPinned_pinned hrows hcols).hcomp (ω := ω) hij hjk hij' hjk
        α (𝟙 _)) ∧
      ∃ e, IsIso e ∧ c = (isPinned_pinned hrows hcols).hcomp (ω := ω) hij hjk hij' hjk
        α (𝟙 _) ≫ e := by
  have hW := isPinned_pinned hrows hcols
  have hg : pinnedImage (𝟙 _ : hW.Cell (levelMap (SimplexCategory.const ⦋0⦌ ⦋N⦌ k) ω) _) =
      u.map (Y.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 2).op) := by
    have e : SimplexCategory.δ (0 : Fin 2) ≫ SimplexCategory.δ (0 : Fin 3) =
        SimplexCategory.const ⦋0⦌ ⦋2⦌ 2 := by decide
    rw [pinnedImage_id, ← e, op_comp, Functor.map_comp, ← HoArrow.map_map]
    refine Eq.trans ?_ (congrArg (HoArrow.map _) h₀).symm
    rw [HoArrow.map_id_arrow]
    exact congrArg HoArrow.id ((levelMap_mapPoint (pinnedι Y) _ ω).symm.trans
      (IsPinned.levelMap_edge_vertex (mapPoint (pinnedι Y) ω) hjk).2.symm)
  obtain ⟨w, hw, hw₂⟩ := exists_triangle_lift_two hrows hcols hij hjk hij' hjk u hs ht α h₂.symm
    (𝟙 _) hg
  obtain ⟨e, he, he₀⟩ : ∃ e, IsIso e ∧ hW.face _ (IsPinned.levelMap_δ_zero ω hij hjk)
      (IsPinned.levelMap_δ_zero ω hij' hjk) w = e := by
    refine ⟨_, isIso_of_isIso_image hrows hcols _ ?_, rfl⟩
    rw [pinnedImage_face hrows hcols, hw]
    exact (congrArg HoArrow.IsIso h₀).mpr (HoArrow.isIso_id _)
  refine ⟨hW.face _ (IsPinned.levelMap_δ_one ω hij hjk) (IsPinned.levelMap_δ_one ω hij' hjk) w,
    by rw [pinnedImage_face hrows hcols, hw]; rfl, ⟨hW.hcomp hij hjk hij hjk (𝟙 _) e, ?_, ?_⟩,
    hW.hcomp hij' hjk hij' hjk (𝟙 _) e, ?_, ?_⟩
  · exact ⟨hW.hcomp hij hjk hij hjk (𝟙 _) (inv e), by simp [hW.hcomp_comp, hW.hcomp_id],
      by simp [hW.hcomp_comp, hW.hcomp_id]⟩
  · rw [hW.hcomp_comp, Category.comp_id, Category.id_comp, hW.hcomp_eq_face w hw₂ he₀]
  · exact ⟨hW.hcomp hij' hjk hij' hjk (𝟙 _) (inv e), by simp [hW.hcomp_comp, hW.hcomp_id],
      by simp [hW.hcomp_comp, hW.hcomp_id]⟩
  · rw [hW.hcomp_comp, Category.comp_id, Category.id_comp, hW.hcomp_eq_face w hw₂ he₀]

end Triangles

end Bridge

end HigherCat
