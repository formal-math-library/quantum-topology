import Canon.CobordismLow.DimensionTwo.Proofs.Generation.MemberClasses
import Canon.CobordismLow.DimensionTwo.Proofs.Slices.CapTriangle

/-!
# Maps out of the boundary of a corner with empty sides

A family at the index of a cut edge, empty at both ends of the edge, and a family without labels
at the index of a configuration, equal to the first without its label along the top triangle, give
a map out of the boundary of the corner: the triangle carries the first and the other three sides
the second.

## Main definitions

* `CobordismLow.Slices.clipTop`, `dropLabel`, `constEnd`: the maps of indices used.
* `CobordismLow.Slices.sidesMap`: the map out of the boundary of the corner.

## Main results

* `CobordismLow.Slices.sidesMap_comp`: it is natural in the diagram.
* `CobordismLow.Slices.reindex_eq_of_forall_notMem`: over a box without points labels do not count.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Set HigherCat Canon.Bordism
open CobordismLow.Local (Index pairIndex vertexMap)

noncomputable section

namespace CobordismLow.Slices

/-- Forgetting the one label at an index. -/
def dropLabel (k : Fin 2 → SimplexCategory) : Index.mk 1 k ⟶ Index.mk 1 k :=
  (Semiadditive.zeroMap _ _, 𝟙 _)

/-- The vertices of a configuration sent to the nearest of those of the top triangle. -/
def clipTop : Index.mk 1 cutEdgeIndex ⟶ Index.mk 1 pairIndex :=
  (𝟙 _, Quiver.Hom.op fun i ↦ SimplexCategory.Hom.mk
    ⟨fun x ↦ ⟨min (x - 1) (2 - 2 * i.val), Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩,
      fun _ _ h ↦ Fin.mk_le_mk.2 (min_le_min_right _ (Nat.sub_le_sub_right h 1))⟩)

/-- An end of a cut edge at all vertices. -/
def constEnd (e : Fin 2) : Index.mk 1 cutEdgeIndex ⟶ Index.mk 1 cutEdgeIndex :=
  (𝟙 _, Quiver.Hom.op fun i ↦ SimplexCategory.Hom.mk
    ⟨fun _ ↦ ⟨min (2 * e.val) (2 - 2 * i.val), Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩,
      fun _ _ _ ↦ le_rfl⟩)

variable {d d' : Index 2} {k : Fin 2 → SimplexCategory}

/-- Maps out of an index with the same labels and vertices are equal. -/
theorem index_hom_ext {f g : Index.mk 1 k ⟶ d} (h₁ : f.1 = g.1)
    (h₂ : ∀ i x, vertexMap f i x = vertexMap g i x) : f = g :=
  Prod.ext h₁ (Quiver.Hom.unop_inj (funext fun i ↦
    SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext (h₂ i)))))

/-- Forgetting the label changes nothing without the label. -/
theorem dropLabel_comp {y : Index.mk 1 k ⟶ d} (h : (0 : Fin 1) ∉ (Local.face y).2) :
    dropLabel k ≫ y = y := by
  refine index_hom_ext ((Semiadditive.zeroMap_comp _).trans
    ((Semiadditive.valuesEquiv _ _).injective (funext fun β ↦ ?_))) fun _ _ ↦ rfl
  obtain rfl : β = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
  exact (not_not.1 (mt Local.mem_labels.2 h)).symm

/-- Level one. -/
abbrev OnTop (z : Index.mk 1 pairIndex ⟶ d) : Prop :=
  ∀ x, (vertexMap z 1 x).val = 1

/-- The vertices of a face on top in the last direction. -/
theorem OnTop.mem {z : Index.mk 1 pairIndex ⟶ d} (h : OnTop z) {w : Fin 3}
    (hw : w ∈ (Local.face z).1 1) : w = 1 := by
  obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hw
  exact Fin.ext (h x)

/-- Faces of faces on top are on top. -/
theorem OnTop.comp {z : Index.mk 1 pairIndex ⟶ d} (h : OnTop z) (g : d ⟶ d') : OnTop (z ≫ g) :=
  fun x ↦ (congrArg Fin.val (Local.vertexMap_comp z g 1 x)).trans (h _)

/-- The vertices of a face on top within the corner are those of the clipped one. -/
theorem topTriangle_comp_clipTop_comp {z : Index.mk 1 pairIndex ⟶ d}
    (hz : Local.face z ∈ Local.cornerBoundary) (h : OnTop z) :
    topTriangle ≫ clipTop ≫ z = z := by
  refine index_hom_ext ((Category.id_comp _).trans (Category.id_comp _)) fun i x ↦ ?_
  have hx : vertexMap z i x ∈ (Local.face z).1 i :=
    Finset.mem_image_of_mem _ (Finset.mem_univ x)
  have hg : vertexMap (topTriangle ≫ clipTop ≫ z) i x =
      vertexMap topTriangle i (vertexMap clipTop i (vertexMap z i x)) := rfl
  rw [hg]
  generalize vertexMap z i x = w at hx
  match i, w, hx with
  | 0, w, hx =>
    exact Fin.ext ((by decide : ∀ w : Fin 4, w ∈ ({1, 2, 3} : Finset (Fin 4)) →
      (vertexMap topTriangle 0 (vertexMap clipTop 0 w)).val = w.val) w (hz.1.1.1 hx))
  | 1, w, hx =>
    obtain rfl := h.mem hx
    exact Fin.ext (by decide)

/-- A face of the boundary not on top reaches the lower level. -/
theorem zero_mem_of_not_onTop {z : Index.mk 1 pairIndex ⟶ d}
    (hz : Local.face z ∈ Local.cornerBoundary) (hnot : ¬ OnTop z) :
    (0 : Fin 3) ∈ (Local.face z).1 1 := by
  by_contra hc
  refine hnot fun w ↦ ?_
  have hw : (vertexMap z 1 w : Fin 3) ∈ (Local.face z).1 1 :=
    Finset.mem_image_of_mem _ (Finset.mem_univ w)
  rcases Finset.mem_insert.1 (hz.1.1.2 hw) with e | e
  · exact absurd (e ▸ hw) hc
  · exact congrArg Fin.val (Finset.mem_singleton.1 e)

/-- A labelled face of the boundary at both levels has one of the ends as its first vertices. -/
theorem exists_forall_eq_end {z : Index.mk 1 pairIndex ⟶ d}
    (hz : Local.face z ∈ Local.cornerBoundary) (hnot : ¬ OnTop z)
    (hl : (0 : Fin 1) ∈ (Local.face z).2) (hone : (1 : Fin 3) ∈ (Local.face z).1 1) :
    ∃ c : Fin 2, ∀ w ∈ (Local.face z).1 0, (w : Fin 4) = ![1, 3] c := by
  have hzero := zero_mem_of_not_onTop hz hnot
  obtain ⟨⟨⟨h0, -⟩, h2⟩, h3⟩ := hz
  have ha : (2 : Fin 4) ∉ (Local.face z).1 0 := fun hc ↦
    h2 ⟨hl, Finset.singleton_subset_iff.2 hc, Finset.singleton_subset_iff.2 hzero⟩
  have three : ∀ w : Fin 4, w ∈ ({1, 2, 3} : Finset (Fin 4)) → w = 1 ∨ w = 2 ∨ w = 3 := by decide
  by_cases h' : (3 : Fin 4) ∈ (Local.face z).1 0
  · refine ⟨1, fun w hw ↦ ?_⟩
    rcases three w (h0 hw) with rfl | rfl | rfl
    · exact absurd ⟨hl, Finset.insert_subset hw (Finset.singleton_subset_iff.2 h'),
        Finset.insert_subset hzero (Finset.singleton_subset_iff.2 hone)⟩ h3
    exacts [absurd hw ha, rfl]
  · refine ⟨0, fun w hw ↦ ?_⟩
    rcases three w (h0 hw) with rfl | rfl | rfl
    exacts [rfl, absurd hw ha, absurd hw h']

/-- A labelled face on top of a face of the boundary not on top is at one end. -/
theorem exists_constEnd {z : Index.mk 1 pairIndex ⟶ d} (hz : Local.face z ∈ Local.cornerBoundary)
    (hnot : ¬ OnTop z) (g : d ⟶ d') (h : OnTop (z ≫ g))
    (hl : (0 : Fin 1) ∈ (Local.face (z ≫ g)).2) :
    ∃ e, constEnd e ≫ clipTop ≫ z ≫ g = clipTop ≫ z ≫ g := by
  obtain ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩ := hz
  have hl' : (0 : Fin 1) ∈ (Local.face z).2 := (Local.face_comp_le z g).2 hl
  have hy0 : ((Local.face (z ≫ g)).1 0 : Finset (Fin 4)) ⊆ (Local.face z).1 0 :=
    (Local.face_comp_le z g).1 0
  have hy1 : ((Local.face (z ≫ g)).1 1 : Finset (Fin 3)) ⊆ (Local.face z).1 1 :=
    (Local.face_comp_le z g).1 1
  obtain ⟨j, hj⟩ := Local.face_nonempty (z ≫ g) 1
  have hone : (1 : Fin 3) ∈ (Local.face z).1 1 := by
    have := h.mem hj
    exact hy1 (this ▸ hj)
  obtain ⟨c, hc⟩ := exists_forall_eq_end ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩ hnot hl' hone
  refine ⟨c, index_hom_ext (Category.id_comp _) fun i x ↦ ?_⟩
  have hx : vertexMap (z ≫ g) i x ∈ (Local.face (z ≫ g)).1 i :=
    Finset.mem_image_of_mem _ (Finset.mem_univ x)
  have hg : vertexMap (constEnd c ≫ clipTop ≫ z ≫ g) i x =
      vertexMap (constEnd c) i (vertexMap clipTop i (vertexMap (z ≫ g) i x)) := rfl
  have hg' : vertexMap (clipTop ≫ z ≫ g) i x = vertexMap clipTop i (vertexMap (z ≫ g) i x) := rfl
  rw [hg, hg']
  generalize vertexMap (z ≫ g) i x = w at hx
  match i, w, hx with
  | 0, w, hx =>
    obtain rfl := hc w (hy0 hx)
    exact (by decide : ∀ c : Fin 2, vertexMap (constEnd c) 0 (vertexMap clipTop 0 (![1, 3] c)) =
      vertexMap clipTop 0 (![1, 3] c)) c
  | 1, w, hx =>
    obtain rfl := h.mem hx
    exact (by decide : ∀ c : Fin 2, vertexMap (constEnd c) 1 (vertexMap clipTop 1 1) =
      vertexMap clipTop 1 1) c

section Diagrams

variable {F F' : Local.Diagram 2} {K : SSet.{0}} (φ : K ⟶ F.obj (Index.mk 1 cutEdgeIndex))
  (ψ : K ⟶ F.obj (Index.mk 1 pairIndex))
  (hψ : ψ ≫ F.map topTriangle = φ ≫ F.map (dropLabel cutEdgeIndex))
  (hφ : ∀ e, φ ≫ F.map (constEnd e) = φ ≫ F.map (dropLabel cutEdgeIndex ≫ constEnd e))

/-- The value on a face. -/
def sidesValue (z : Index.mk 1 pairIndex ⟶ d) : K ⟶ F.obj d :=
  if OnTop z then φ ≫ F.map (clipTop ≫ z) else ψ ≫ F.map (dropLabel pairIndex ≫ z)

include hψ hφ in
/-- The values of faces of faces. -/
theorem sidesValue_comp {z : Index.mk 1 pairIndex ⟶ d}
    (hz : Local.face z ∈ Local.cornerBoundary) (g : d ⟶ d') :
    sidesValue φ ψ (z ≫ g) = sidesValue φ ψ z ≫ F.map g := by
  unfold sidesValue
  by_cases h : OnTop z
  · rw [if_pos h, if_pos (h.comp g), Category.assoc, ← F.map_comp, Category.assoc]
  by_cases h' : OnTop (z ≫ g)
  · rw [if_neg h, if_pos h', Category.assoc, ← F.map_comp, Category.assoc]
    have hy : Local.face (z ≫ g) ∈ Local.cornerBoundary :=
      Local.cornerBoundary.lower (Local.face_comp_le z g) hz
    have e : dropLabel pairIndex ≫ z ≫ g =
        topTriangle ≫ dropLabel cutEdgeIndex ≫ clipTop ≫ z ≫ g := by
      conv_lhs => rw [← topTriangle_comp_clipTop_comp hy h']
      exact index_hom_ext rfl fun _ _ ↦ rfl
    have e' : φ ≫ F.map (clipTop ≫ z ≫ g) =
        φ ≫ F.map (dropLabel cutEdgeIndex ≫ clipTop ≫ z ≫ g) := by
      by_cases hl : (0 : Fin 1) ∈ (Local.face (z ≫ g)).2
      · obtain ⟨c, hc⟩ := exists_constEnd hz h g h' hl
        conv_lhs => rw [← hc, F.map_comp, ← Category.assoc, hφ c, Category.assoc, ← F.map_comp,
          Category.assoc, hc]
      · have hd : dropLabel cutEdgeIndex ≫ clipTop ≫ z ≫ g =
            clipTop ≫ dropLabel pairIndex ≫ z ≫ g := index_hom_ext rfl fun _ _ ↦ rfl
        rw [hd, dropLabel_comp hl]
    rw [e', e, F.map_comp topTriangle, reassoc_of% hψ, ← F.map_comp, ← Category.assoc (dropLabel _)
      (dropLabel _)]
    rw [show dropLabel cutEdgeIndex ≫ dropLabel cutEdgeIndex = dropLabel cutEdgeIndex from
      index_hom_ext (Semiadditive.zeroMap_comp _) fun _ _ ↦ rfl]
  · rw [if_neg h, if_neg h', Category.assoc, ← F.map_comp, Category.assoc]

/-- **The map out of the boundary of the corner.** -/
def sidesMap : (Local.part Local.cornerBoundary).toDiagram ⋙ tensorRight K ⟶ F where
  app d :=
    { app := fun l ↦ ↾fun y ↦ (sidesValue φ ψ (y.1.1 : Index.mk 1 pairIndex ⟶ d)).app l y.2
      naturality := fun _ _ f ↦ ConcreteCategory.hom_ext _ _ fun y ↦
        NatTrans.naturality_apply (sidesValue φ ψ (y.1.1 : Index.mk 1 pairIndex ⟶ d)) f y.2 }
  naturality _ _ g := SSet.hom_ext fun l ↦ ConcreteCategory.hom_ext _ _ fun y ↦
    ConcreteCategory.congr_hom (NatTrans.congr_app (sidesValue_comp φ ψ hψ hφ y.1.2 g) l) y.2

include hψ in
/-- The hypotheses are kept by maps of diagrams. -/
theorem map_dropLabel_postcomp (η : F ⟶ F') :
    (ψ ≫ η.app _) ≫ F'.map topTriangle = (φ ≫ η.app _) ≫ F'.map (dropLabel cutEdgeIndex) := by
  rw [Category.assoc, ← η.naturality, reassoc_of% hψ, η.naturality, Category.assoc]

include hφ in
/-- The hypotheses at the ends are kept by maps of diagrams. -/
theorem map_constEnd_postcomp (η : F ⟶ F') (e : Fin 2) :
    (φ ≫ η.app _) ≫ F'.map (constEnd e) =
      (φ ≫ η.app _) ≫ F'.map (dropLabel cutEdgeIndex ≫ constEnd e) := by
  rw [Category.assoc, ← η.naturality, reassoc_of% hφ e, η.naturality, Category.assoc]

/-- The map is natural in the diagram. -/
theorem sidesMap_comp (η : F ⟶ F') :
    sidesMap φ ψ hψ hφ ≫ η = sidesMap (φ ≫ η.app _) (ψ ≫ η.app _)
      (map_dropLabel_postcomp φ ψ hψ η) (map_constEnd_postcomp φ hφ η) := by
  refine NatTrans.ext (funext fun d ↦ SSet.hom_ext fun l ↦ ConcreteCategory.hom_ext _ _ fun y ↦ ?_)
  show (η.app d).app l ((sidesValue φ ψ (y.1.1 : Index.mk 1 pairIndex ⟶ d)).app l y.2) =
    (sidesValue (φ ≫ η.app _) (ψ ≫ η.app _) (y.1.1 : Index.mk 1 pairIndex ⟶ d)).app l y.2
  have e : sidesValue φ ψ (y.1.1 : Index.mk 1 pairIndex ⟶ d) ≫ η.app d =
      sidesValue (φ ≫ η.app _) (ψ ≫ η.app _) (y.1.1 : Index.mk 1 pairIndex ⟶ d) := by
    unfold sidesValue
    split <;> rw [Category.assoc, η.naturality, Category.assoc]
  exact ConcreteCategory.congr_hom (NatTrans.congr_app e l) y.2

/-- The values over parameters read along a map of them. -/
theorem comp_sidesValue {L : SSet.{0}} (t : L ⟶ K) (z : Index.mk 1 pairIndex ⟶ d) :
    sidesValue (t ≫ φ) (t ≫ ψ) z = t ≫ sidesValue φ ψ z := by
  unfold sidesValue
  split <;> exact Category.assoc _ _ _

end Diagrams

section Vertices

variable {F F' : Local.Diagram 2} (x : (F.obj (Index.mk 1 cutEdgeIndex)) _⦋0⦌)
  (y : (F.obj (Index.mk 1 pairIndex)) _⦋0⦌)
  (hy : (F.map topTriangle).app _ y = (F.map (dropLabel cutEdgeIndex)).app _ x)
  (hx : ∀ e, (F.map (constEnd e)).app _ x =
    (F.map (dropLabel cutEdgeIndex ≫ constEnd e)).app _ x)

/-- The one parameter. -/
abbrev pointVertex (l : SimplexCategoryᵒᵖ) : (Δ[0] : SSet.{0}).obj l :=
  SSet.stdSimplex.objEquiv.symm (SimplexCategory.const l.unop ⦋0⦌ 0)

include hy in
/-- The hypothesis along the triangle, for constant maps. -/
theorem const_map_topTriangle : (SSet.const y : (Δ[0] : SSet.{0}) ⟶ _) ≫ F.map topTriangle =
    SSet.const x ≫ F.map (dropLabel cutEdgeIndex) := by
  rw [SSet.const_comp, SSet.const_comp, hy]

include hx in
/-- The hypothesis at the ends, for constant maps. -/
theorem const_map_constEnd (e : Fin 2) :
    (SSet.const x : (Δ[0] : SSet.{0}) ⟶ _) ≫ F.map (constEnd e) =
      SSet.const x ≫ F.map (dropLabel cutEdgeIndex ≫ constEnd e) := by
  rw [SSet.const_comp, SSet.const_comp, hx e]

/-- The map out of the boundary of the corner given by two vertices. -/
def sidesAt : (Local.part Local.cornerBoundary).toDiagram ⟶ F :=
  Local.insertParam _ (pointVertex (op ⦋0⦌)) ≫ sidesMap (SSet.const x) (SSet.const y)
    (const_map_topTriangle x y hy) (const_map_constEnd x hx)

/-- Its value on a face. -/
theorem sidesAt_app {l : SimplexCategoryᵒᵖ}
    (z : ((Local.part Local.cornerBoundary).toDiagram.obj d).obj l) :
    ((sidesAt x y hy hx).app d).app l z =
      (sidesValue (SSet.const x) (SSet.const y) (z.1 : Index.mk 1 pairIndex ⟶ d)).app l
        (pointVertex l) :=
  congrArg ((sidesValue (SSet.const x) (SSet.const y) (z.1 : Index.mk 1 pairIndex ⟶ d)).app l)
    (SSet.stdSimplex.objEquiv.injective (Subsingleton.elim _ _))

include hy in
/-- The hypothesis along the triangle is kept by maps of diagrams. -/
theorem map_topTriangle_app (η : F ⟶ F') :
    (F'.map topTriangle).app _ ((η.app _).app _ y) =
      (F'.map (dropLabel cutEdgeIndex)).app _ ((η.app _).app _ x) := by
  rw [← NatTrans.comp_app_apply, ← NatTrans.comp_app_apply, ← η.naturality, ← η.naturality,
    NatTrans.comp_app_apply, NatTrans.comp_app_apply, hy]

include hx in
/-- The hypothesis at the ends is kept by maps of diagrams. -/
theorem map_constEnd_app (η : F ⟶ F') (e : Fin 2) :
    (F'.map (constEnd e)).app _ ((η.app _).app _ x) =
      (F'.map (dropLabel cutEdgeIndex ≫ constEnd e)).app _ ((η.app _).app _ x) := by
  rw [← NatTrans.comp_app_apply, ← NatTrans.comp_app_apply, ← η.naturality, ← η.naturality,
    NatTrans.comp_app_apply, NatTrans.comp_app_apply, hx e]

/-- Maps of diagrams take these maps to those of the images. -/
theorem sidesAt_comp (η : F ⟶ F') :
    sidesAt x y hy hx ≫ η = sidesAt ((η.app _).app _ x) ((η.app _).app _ y)
      (map_topTriangle_app x y hy η) (map_constEnd_app x hx η) := by
  simp only [sidesAt, Category.assoc, sidesMap_comp, SSet.const_comp]

/-- Forgetting the label of a clipped family. -/
theorem clipTop_comp_dropLabel_comp_topTriangle :
    clipTop ≫ dropLabel pairIndex ≫ topTriangle = dropLabel cutEdgeIndex := by
  refine index_hom_ext ((Category.id_comp _).trans (Semiadditive.zeroMap_comp _)) fun i x ↦ ?_
  match i, x with
  | 0, x => exact Fin.ext ((by decide : ∀ w : Fin 3,
      (vertexMap clipTop 0 (vertexMap topTriangle 0 w)).val = w.val) x)
  | 1, x => exact Fin.ext ((by decide : ∀ w : Fin 1,
      (vertexMap clipTop 1 (vertexMap topTriangle 1 w)).val = w.val) x)

/-- The family without its label on all of the configuration. -/
abbrev plainExtension : (F.obj (Index.mk 1 pairIndex)) _⦋0⦌ :=
  (F.map (clipTop ≫ dropLabel pairIndex)).app _ x

/-- It extends the family without its label. -/
theorem map_topTriangle_plainExtension : (F.map topTriangle).app _ (plainExtension x) =
    (F.map (dropLabel cutEdgeIndex)).app _ x := by
  rw [plainExtension, ← NatTrans.comp_app_apply, ← F.map_comp, Category.assoc,
    clipTop_comp_dropLabel_comp_topTriangle]

/-- The map given by a vertex, the other sides read from it without its label. -/
abbrev plainSides : (Local.part Local.cornerBoundary).toDiagram ⟶ F :=
  sidesAt x (plainExtension x) (map_topTriangle_plainExtension x) hx

end Vertices

section Homotopy

variable {F : Local.Diagram 2}

/-- **An edge of such pairs gives homotopic restrictions.** -/
theorem isHomotopic_precomp_sidesAt (σ : (F.obj (Index.mk 1 cutEdgeIndex)) _⦋1⦌)
    (τ : (F.obj (Index.mk 1 pairIndex)) _⦋1⦌)
    (hτ : (F.map topTriangle).app _ τ = (F.map (dropLabel cutEdgeIndex)).app _ σ)
    (hσ : ∀ e, (F.map (constEnd e)).app _ σ =
      (F.map (dropLabel cutEdgeIndex ≫ constEnd e)).app _ σ)
    {x x' : (F.obj (Index.mk 1 cutEdgeIndex)) _⦋0⦌} {y y' : (F.obj (Index.mk 1 pairIndex)) _⦋0⦌}
    (hy : (F.map topTriangle).app _ y = (F.map (dropLabel cutEdgeIndex)).app _ x)
    (hy' : (F.map topTriangle).app _ y' = (F.map (dropLabel cutEdgeIndex)).app _ x')
    (hx : ∀ e, (F.map (constEnd e)).app _ x =
      (F.map (dropLabel cutEdgeIndex ≫ constEnd e)).app _ x)
    (hx' : ∀ e, (F.map (constEnd e)).app _ x' =
      (F.map (dropLabel cutEdgeIndex ≫ constEnd e)).app _ x')
    (h₁ : (F.obj _).δ 1 σ = x ∧ (F.obj _).δ 1 τ = y)
    (h₀ : (F.obj _).δ 0 σ = x' ∧ (F.obj _).δ 0 τ = y')
    (G : Local.Diagram 2) :
    Canon.IsHomotopic (Canon.mapSpace.precomp (sidesAt x y hy hx) G)
      (Canon.mapSpace.precomp (sidesAt x' y' hy' hx') G) := by
  let φ := SSet.yonedaEquiv.symm σ
  let ψ := SSet.yonedaEquiv.symm τ
  have hψ : ψ ≫ F.map topTriangle = φ ≫ F.map (dropLabel cutEdgeIndex) := by
    rw [SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_comp, hτ]
  have hφ : ∀ e, φ ≫ F.map (constEnd e) = φ ≫ F.map (dropLabel cutEdgeIndex ≫ constEnd e) :=
    fun e ↦ by rw [SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_comp, hσ e]
  have key : ∀ (i : Fin 2) (a : (F.obj (Index.mk 1 cutEdgeIndex)) _⦋0⦌)
      (b : (F.obj (Index.mk 1 pairIndex)) _⦋0⦌) (ha : ∀ e, (F.map (constEnd e)).app _ a =
        (F.map (dropLabel cutEdgeIndex ≫ constEnd e)).app _ a)
      (hb : (F.map topTriangle).app _ b = (F.map (dropLabel cutEdgeIndex)).app _ a)
      (_ : (F.obj _).δ i σ = a) (_ : (F.obj _).δ i τ = b) (d : Index 2) (l : SimplexCategoryᵒᵖ)
      (z : ((Local.part Local.cornerBoundary).toDiagram.obj d).obj l),
      ((sidesAt a b hb ha).app d).app l z =
        (sidesValue φ ψ (z.1 : Index.mk 1 pairIndex ⟶ d)).app l
          ((SSet.stdSimplex.δ i).app l (pointVertex l)) := by
    intro i a b ha hb hia hib d l z
    refine (sidesAt_app a b hb ha z).trans ?_
    have ea : SSet.stdSimplex.δ i ≫ φ = SSet.const a := SSet.yonedaEquiv.injective (by
      rw [SSet.stdSimplex.δ_comp_yonedaEquiv_symm, Equiv.apply_symm_apply, hia]
      exact (SSet.yonedaEquiv_const a).symm)
    have eb : SSet.stdSimplex.δ i ≫ ψ = SSet.const b := SSet.yonedaEquiv.injective (by
      rw [SSet.stdSimplex.δ_comp_yonedaEquiv_symm, Equiv.apply_symm_apply, hib]
      exact (SSet.yonedaEquiv_const b).symm)
    rw [← ea, ← eb]
    exact ConcreteCategory.congr_hom (NatTrans.congr_app
      (comp_sidesValue φ ψ (SSet.stdSimplex.δ i) (z.1 : Index.mk 1 pairIndex ⟶ d)) l) _
  exact .of_homotopy _
    (Canon.mapSpace.ι₀_precompHomotopy (H := sidesMap φ ψ hψ hφ) (fun d ↦ SSet.hom_ext fun l ↦
      ConcreteCategory.hom_ext _ _ fun z ↦ ((key 1 x y hx hy h₁.1 h₁.2 d l z).trans
        (congrArg ((sidesValue φ ψ (z.1 : Index.mk 1 pairIndex ⟶ d)).app l)
          (SSet.stdSimplex.objEquiv.injective
            (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun _ ↦ rfl)))))).symm) G)
    (Canon.mapSpace.ι₁_precompHomotopy (H := sidesMap φ ψ hψ hφ) (fun d ↦ SSet.hom_ext fun l ↦
      ConcreteCategory.hom_ext _ _ fun z ↦ ((key 0 x' y' hx' hy' h₀.1 h₀.2 d l z).trans
        (congrArg ((sidesValue φ ψ (z.1 : Index.mk 1 pairIndex ⟶ d)).app l)
          (SSet.stdSimplex.objEquiv.injective
            (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun _ ↦ rfl)))))).symm) G)

end Homotopy


/-- Over a box without points of a family the labels do not count. -/
theorem reindex_eq_of_forall_notMem {n m m' : ℕ} {k k' : Fin n → ℕ} {a b : SimplexCategory}
    {D : FieldType n} (σ : StructuredFamily (fieldStructure D) m k b)
    (φ φ' : Fin m → Option (Fin m')) (θ : ∀ i, Fin (k' i + 1) →o Fin (k i + 1)) (f : a ⟶ b)
    (h : ∀ p : Point n a.len, (p.1, Canon.TopologicalSimplex.map f p.2) ∈ σ.family.total →
      timeParam p ∉ (σ.family.intervals.reindex θ f).box) :
    σ.reindex φ θ f = σ.reindex φ' θ f := by
  refine StructuredFamily.eq_of_value_eq (BordismFamily.ext rfl (funext fun β ↦ Set.ext fun p ↦
    iff_of_false ?_ ?_)) fun p hp _ ↦ ?_
  · exact fun hp ↦ by
      obtain ⟨hb, γ, -, hγ⟩ := hp
      exact h p (σ.family.mem_total_of_mem_part hγ) hb
  · exact fun hp ↦ by
      obtain ⟨hb, γ, -, hγ⟩ := hp
      exact h p (σ.family.mem_total_of_mem_part hγ) hb
  · obtain ⟨β, hβ⟩ := mem_iUnion.1 hp
    obtain ⟨hb, γ, -, hγ⟩ := hβ
    exact absurd hb (h p (σ.family.mem_total_of_mem_part hγ))

end CobordismLow.Slices
