import Canon.CobordismLow.Structured.Proofs.Local.Subdiagram
import Canon.Other.Proofs.Lemmas.HigherCategory.MappingSpace.Yoneda
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Pi
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Order.UpperLower.CompleteLattice
import Mathlib.Order.UpperLower.Principal

/-!
# Faces of the corepresentable diagrams in several directions

A map out of the index `(⟨r⟩, k)` has a face: in each direction the set of vertices which it uses,
and the set of labels which it does not send to the base point. A downward closed set of faces
cuts out a subdiagram of the corepresentable diagram, and the inert map of a face identifies the
maps with smaller face with the corepresentable diagram of a smaller index.

## Main definitions

* `CobordismLow.Local.Face`, `face`: the faces, and the face of a map out of an index.
* `CobordismLow.Local.part`: the subdiagram of a downward closed set of faces.
* `CobordismLow.Local.faceHom`, `faceMap`: inert maps and their maps of diagrams.
* `CobordismLow.Local.boundary`, `hullBoundary`: the proper faces, and the faces which miss an
  end in some direction or a label.
* `CobordismLow.Local.IsConvex`: sets of faces closed under spanning boxes.

## Main results

* `CobordismLow.Local.isLocal_part_attach`: attaching the maps below a face.
* `CobordismLow.Local.isLocal_part_of_boundary`, `isLocal_part_of_hullBoundary`: inclusions of
  sets of faces are local when the boundaries of the faces added are.
-/

open CategoryTheory Simplicial Opposite HigherCat

namespace CobordismLow.Local

variable {N r p : ℕ} {k q : Fin N → SimplexCategory} {d d' : Index N}

/-- A face of `(⟨r⟩, k)`: a set of vertices in each direction and a set of labels. -/
abbrev Face (r : ℕ) (k : Fin N → SimplexCategory) : Type :=
  (∀ i, Finset (Fin ((k i).len + 1))) × Finset (Fin r)

/-- The face of everything. -/
def topFace (r : ℕ) (k : Fin N → SimplexCategory) : Face r k :=
  (fun _ ↦ Finset.univ, Finset.univ)

/-- A face lies below the face of everything. -/
theorem le_topFace (G : Face r k) : G ≤ topFace r k :=
  Prod.le_def.2 ⟨fun _ ↦ Finset.subset_univ _, Finset.subset_univ _⟩

/-- The map of vertices of a map out of an index in one direction. -/
def vertexMap (f : Index.mk r k ⟶ d) (i : Fin N) :
    Fin ((d.2.unop i).len + 1) →o Fin ((k i).len + 1) :=
  (f.2.unop i).toOrderHom

/-- The map of labels of a map out of an index, the base point being `0`. -/
def labelMap {m : ℕ} {a : (Fin N → SimplexCategory)ᵒᵖ}
    (f : Index.mk r k ⟶ ((m : SegalGamma), a)) : Fin (r + 1) → Fin (m + 1) :=
  f.1.hom.toFun

/-- The labels which a map out of an index does not send to the base point. -/
def labels (f : Index.mk r k ⟶ d) : Finset (Fin r) :=
  Finset.univ.filter fun β ↦ labelMap (m := d.1) (a := d.2) f β.succ ≠ 0

/-- The face of a map out of an index. -/
def face (f : Index.mk r k ⟶ d) : Face r k :=
  (fun i ↦ Finset.univ.image (vertexMap f i), labels f)

/-- A label is in the face exactly when it is not sent to the base point. -/
theorem mem_labels {f : Index.mk r k ⟶ d} {β : Fin r} :
    β ∈ labels f ↔ labelMap (m := d.1) (a := d.2) f β.succ ≠ 0 := by
  simp [labels]

/-- The vertices of a composite. -/
theorem vertexMap_comp (f : Index.mk r k ⟶ d) (a : d ⟶ d') (i : Fin N)
    (x : Fin ((d'.2.unop i).len + 1)) :
    vertexMap (f ≫ a) i x = vertexMap f i ((a.2.unop i).toOrderHom x) :=
  rfl

/-- In each direction the face of a map has a vertex. -/
theorem face_nonempty (f : Index.mk r k ⟶ d) (i : Fin N) : ((face f).1 i).Nonempty :=
  Finset.univ_nonempty.image _

/-- The face of a composite is below that of the first map. -/
theorem face_comp_le (f : Index.mk r k ⟶ d) (a : d ⟶ d') : face (f ≫ a) ≤ face f := by
  refine ⟨fun i x hx ↦ ?_, fun β hβ ↦ ?_⟩
  · obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hx
    exact Finset.mem_image.2 ⟨_, Finset.mem_univ _, (vertexMap_comp f a i j).symm⟩
  · refine mem_labels.2 fun h ↦ mem_labels.1 hβ ?_
    change a.1.hom.toFun (labelMap (m := d.1) (a := d.2) f β.succ) = _
    rw [h]
    exact a.1.hom.map_point

/-- The subdiagram of the maps with face in a downward closed set. -/
def part (s : LowerSet (Face r k)) : Sub (corep (Index.mk r k)) :=
  Sub.ofMem (fun {d _} x ↦ face (d := d) x ∈ s) (fun _ _ h ↦ h)
    fun {d d'} a _ z h ↦ s.lower (face_comp_le (d := d) (d' := d') z a) h

/-- Larger sets of faces give larger subdiagrams. -/
theorem part_mono {s t : LowerSet (Face r k)} (h : s ≤ t) : part s ≤ part t :=
  fun _ _ _ hx ↦ h hx

/-- Only the faces with vertices in every direction matter. -/
theorem part_congr {s t : LowerSet (Face r k)}
    (h : ∀ G : Face r k, (∀ i, (G.1 i).Nonempty) → (G ∈ s ↔ G ∈ t)) : part s = part t :=
  Sub.ext fun {d _} x ↦ h _ (face_nonempty (d := d) x)

/-- The set of all faces gives the whole diagram. -/
theorem part_eq_full {s : LowerSet (Face r k)} (h : topFace r k ∈ s) : part s = Sub.full _ :=
  Sub.ext fun _ ↦ iff_of_true (s.lower (le_topFace _) h) trivial

/-- The inclusion of the subdiagram of all faces is local. -/
theorem isLocal_part_top {s : LowerSet (Face r k)} (h : topFace r k ∈ s) :
    IsLocal (part s).ι := by
  rw [part_eq_full h]
  have := Sub.isIso_ι_full (corep (Index.mk r k))
  exact isLocal_of_isIso _

/-! ### Inert maps -/

/-- The inert map which keeps the vertices in the images of `v` and the labels in that of `l`. -/
noncomputable def faceHom (v : ∀ i, Fin ((q i).len + 1) ↪o Fin ((k i).len + 1))
    (l : Fin p ↪ Fin r) : Index.mk r k ⟶ Index.mk p q :=
  (InducedCategory.homMk
    { toFun := Function.extend (fun i ↦ (l i).succ) Fin.succ fun _ ↦ (0 : Fin (p + 1))
      map_point := Function.extend_apply' _ _ _ fun ⟨_, h⟩ ↦ Fin.succ_ne_zero _ h },
    Quiver.Hom.op fun i ↦ SimplexCategory.Hom.mk (v i).toOrderHom)

variable (v : ∀ i, Fin ((q i).len + 1) ↪o Fin ((k i).len + 1)) (l : Fin p ↪ Fin r)

/-- The face of `(⟨r⟩, k)` corresponding to a face of the smaller index. -/
def embFace (G : Face p q) : Face r k :=
  (fun i ↦ (G.1 i).map (v i).toEmbedding, G.2.map l)

/-- Smaller faces of the smaller index correspond to smaller faces. -/
theorem embFace_mono {G H : Face p q} (h : G ≤ H) : embFace v l G ≤ embFace v l H :=
  Prod.le_def.2 ⟨fun i ↦ Finset.map_subset_map.2 (h.1 i), Finset.map_subset_map.2 h.2⟩

/-- The correspondence of faces is injective. -/
theorem embFace_injective : Function.Injective (embFace v l) := fun _ _ h ↦
  Prod.ext (funext fun i ↦ Finset.map_injective (v i).toEmbedding
    (congrFun (congrArg Prod.fst h) i)) (Finset.map_injective l (congrArg Prod.snd h))

/-- The inert map sends the labels kept to themselves. -/
theorem labelMap_faceHom_comp (g : Index.mk p q ⟶ d) (i : Fin p) :
    labelMap (m := d.1) (a := d.2) (faceHom v l ≫ g) (l i).succ =
      labelMap (m := d.1) (a := d.2) g i.succ := by
  have hi : Function.Injective fun i ↦ (l i).succ := (Fin.succ_injective _).comp l.injective
  refine congrArg (labelMap (m := d.1) (a := d.2) g) ?_
  exact hi.extend_apply Fin.succ (fun _ ↦ (0 : Fin (p + 1))) i

/-- The inert map sends the other labels to the base point. -/
theorem labelMap_faceHom_comp_eq_zero (g : Index.mk p q ⟶ d) {β : Fin r}
    (h : ∀ i, l i ≠ β) : labelMap (m := d.1) (a := d.2) (faceHom v l ≫ g) β.succ = 0 := by
  refine Eq.trans (congrArg (labelMap (m := d.1) (a := d.2) g) ?_) g.1.hom.map_point
  exact Function.extend_apply' Fin.succ (fun _ ↦ (0 : Fin (p + 1))) _ fun ⟨i, hi⟩ ↦
    h i (Fin.succ_injective _ hi)

/-- The face of a composite with an inert map. -/
theorem face_faceHom_comp (g : Index.mk p q ⟶ d) :
    face (faceHom v l ≫ g) = embFace v l (face g) := by
  refine Prod.ext (funext fun i ↦ ?_) (Finset.ext fun β ↦ ?_)
  · change Finset.univ.image (fun x ↦ v i (vertexMap g i x)) =
      (Finset.univ.image _).map (v i).toEmbedding
    rw [Finset.map_eq_image, Finset.image_image]
    rfl
  · change β ∈ labels _ ↔ β ∈ (labels g).map l
    rw [Finset.mem_map, mem_labels]
    by_cases h : ∃ i, l i = β
    · obtain ⟨i, rfl⟩ := h
      rw [labelMap_faceHom_comp]
      exact ⟨fun hi ↦ ⟨i, mem_labels.2 hi, rfl⟩, fun ⟨j, hj, e⟩ ↦ l.injective e ▸ mem_labels.1 hj⟩
    · push Not at h
      exact iff_of_false (not_not.2 (labelMap_faceHom_comp_eq_zero v l g h))
        fun ⟨j, _, e⟩ ↦ h j e

/-- Composing with an inert map is injective. -/
theorem faceHom_comp_injective {g g' : Index.mk p q ⟶ d}
    (h : faceHom v l ≫ g = faceHom v l ≫ g') : g = g' := by
  refine Prod.ext (InducedCategory.hom_ext (Pointed.Hom.ext (funext fun j ↦ ?_)))
    (Quiver.Hom.unop_inj (funext fun i ↦ SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _
      (funext fun j ↦ ?_))))
  · obtain rfl | ⟨i, rfl⟩ := Fin.eq_zero_or_eq_succ (j : Fin (p + 1))
    · exact g.1.hom.map_point.trans g'.1.hom.map_point.symm
    · exact (labelMap_faceHom_comp v l g i).symm.trans
        ((congrArg (fun f ↦ labelMap (m := d.1) (a := d.2) f (l i).succ) h).trans
          (labelMap_faceHom_comp v l g' i))
  · exact (v i).injective (congrArg (fun f : Index.mk r k ⟶ d ↦ vertexMap f i j) h)

/-- The maps which factor through an inert map are those with face below it. -/
theorem exists_faceHom_comp {f : Index.mk r k ⟶ d}
    (h : face f ≤ embFace v l (topFace p q)) :
    ∃ g : Index.mk p q ⟶ d, faceHom v l ≫ g = f := by
  have hv : ∀ i j, ∃ x, v i x = vertexMap f i j := fun i j ↦ by
    obtain ⟨x, -, hx⟩ := Finset.mem_map.1
      (h.1 i (Finset.mem_image_of_mem _ (Finset.mem_univ j)))
    exact ⟨x, hx⟩
  choose u hu using hv
  let g : Index.mk p q ⟶ d :=
    (InducedCategory.homMk
      { toFun := fun j : Fin (p + 1) ↦ (Fin.cases 0
          (fun i ↦ labelMap (m := d.1) (a := d.2) f (l i).succ) j)
        map_point := rfl },
      Quiver.Hom.op fun i ↦ SimplexCategory.Hom.mk ⟨u i, fun a b hab ↦
        (v i).le_iff_le.1 (by rw [hu, hu]; exact (vertexMap f i).monotone hab)⟩)
  refine ⟨g, Prod.ext (InducedCategory.hom_ext (Pointed.Hom.ext (funext fun j ↦ ?_)))
    (Quiver.Hom.unop_inj (funext fun i ↦ SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _
      (funext fun j ↦ ?_))))⟩
  · obtain rfl | ⟨β, rfl⟩ := Fin.eq_zero_or_eq_succ (j : Fin (r + 1))
    · exact (faceHom v l ≫ g).1.hom.map_point.trans f.1.hom.map_point.symm
    · by_cases hβ : ∃ i, l i = β
      · obtain ⟨i, rfl⟩ := hβ
        exact (labelMap_faceHom_comp v l g i).trans rfl
      · push Not at hβ
        refine (labelMap_faceHom_comp_eq_zero v l g hβ).trans ?_
        by_contra hne
        obtain ⟨i, -, hi⟩ := Finset.mem_map.1 (h.2 (mem_labels.2 (Ne.symm hne)))
        exact hβ i hi
  · exact hu i j

/-- The map of corepresentable diagrams of an inert map. -/
noncomputable def faceMap : corep (Index.mk p q) ⟶ corep (Index.mk r k) :=
  corepMap (faceHom v l)

/-- A downward closed set of faces pulled back to the smaller index. -/
def pullFaces (s : LowerSet (Face r k)) : LowerSet (Face p q) where
  carrier := {G | embFace v l G ∈ s}
  lower' _ _ hle h := s.lower (embFace_mono v l hle) h

/-- Membership in the pulled back set of faces. -/
theorem mem_pullFaces {s : LowerSet (Face r k)} {G : Face p q} :
    G ∈ pullFaces v l s ↔ embFace v l G ∈ s :=
  Iff.rfl

/-- The preimage of a part along the map of an inert map. -/
theorem preimage_part (s : LowerSet (Face r k)) :
    Sub.preimage (faceMap v l) (part s) = part (pullFaces v l s) :=
  Sub.ext fun {d _} x ↦ iff_of_eq (congrArg (· ∈ s) (face_faceHom_comp (d := d) v l x))

/-- Attaching the maps below a face is local when the part already there pulls back to a local
part of the smaller index. -/
theorem isLocal_part_attach {s t : LowerSet (Face r k)} (hle : s ≤ t)
    (htop : embFace v l (topFace p q) ∈ t)
    (hcover : ∀ G ∈ t, G ∈ s ∨ G ≤ embFace v l (topFace p q))
    (h : IsLocal (part (pullFaces v l s)).ι) : IsLocal (Sub.homOfLE (part_mono hle)) := by
  refine Sub.isLocal_of_attach (faceMap v l) _ (fun {d _} z ↦ ?_) (fun {d _} z hz ↦ ?_)
    (fun {d _} y y' _ _ e ↦ faceHom_comp_injective (d := d) v l e) (preimage_part v l s ▸ h)
  · refine (congrArg (· ∈ t) (face_faceHom_comp (d := d) v l z)).mpr ?_
    exact t.lower (embFace_mono v l (le_topFace _)) htop
  · exact (hcover _ hz).imp id fun hG ↦ exists_faceHom_comp (d := d) v l hG

omit v l in
/-- The inclusion of equal parts is local. -/
theorem isLocal_homOfLE_part {s t : LowerSet (Face r k)} (hle : s ≤ t) (e : part s = part t) :
    IsLocal (Sub.homOfLE (part_mono hle)) := by
  have hts : part t ≤ part s := e ▸ le_rfl
  have : IsIso (Sub.homOfLE (part_mono hle)) := ⟨Sub.homOfLE hts, rfl, rfl⟩
  exact isLocal_of_isIso _

/-! ### The index of a face -/

/-- The multi-index of a face: in each direction one less than the number of its vertices. -/
def faceIndex (G : Face r k) : Fin N → SimplexCategory :=
  fun i ↦ ⦋(G.1 i).card - 1⦌

/-- The vertices of a face in increasing order, in each direction. -/
def faceVertices (G : Face r k) (hG : ∀ i, (G.1 i).Nonempty) (i : Fin N) :
    Fin ((faceIndex G i).len + 1) ↪o Fin ((k i).len + 1) :=
  (G.1 i).orderEmbOfFin (show (G.1 i).card = (G.1 i).card - 1 + 1 by
    have := (hG i).card_pos
    omega)

/-- The labels of a face in increasing order. -/
def faceLabels (G : Face r k) : Fin G.2.card ↪ Fin r :=
  (G.2.orderEmbOfFin rfl).toEmbedding

omit v l in
/-- A face is the image of the face of everything of its index. -/
theorem embFace_faceVertices (G : Face r k) (hG : ∀ i, (G.1 i).Nonempty) :
    embFace (faceVertices G hG) (faceLabels G) (topFace G.2.card (faceIndex G)) = G :=
  Prod.ext (funext fun _ ↦ Finset.map_orderEmbOfFin_univ _ _) (Finset.map_orderEmbOfFin_univ _ _)

/-- The size of an index: the sum of its lengths in all directions. -/
def size (k : Fin N → SimplexCategory) : ℕ :=
  ∑ i, (k i).len

omit v l in
/-- The index of a face is at most as long in each direction. -/
theorem len_faceIndex_le (G : Face r k) (i : Fin N) : (faceIndex G i).len ≤ (k i).len := by
  have := (Finset.card_le_univ (G.1 i)).trans (Fintype.card_fin _).le
  change (G.1 i).card - 1 ≤ _
  omega

omit v l in
/-- The index of a face is no larger. -/
theorem size_faceIndex_le (G : Face r k) : size (faceIndex G) ≤ size k :=
  Finset.sum_le_sum fun i _ ↦ len_faceIndex_le G i

omit v l in
/-- The index of a face which misses a vertex is smaller. -/
theorem size_faceIndex_lt {G : Face r k} {i : Fin N} (hne : (G.1 i).Nonempty)
    {x : Fin ((k i).len + 1)} (hx : x ∉ G.1 i) : size (faceIndex G) < size k := by
  refine Finset.sum_lt_sum (fun j _ ↦ len_faceIndex_le G j) ⟨i, Finset.mem_univ _, ?_⟩
  have := (Finset.card_lt_iff_ne_univ (G.1 i)).2 fun h ↦ hx (h ▸ Finset.mem_univ x)
  rw [Fintype.card_fin] at this
  have := hne.card_pos
  change (G.1 i).card - 1 < _
  omega

/-! ### Boundaries -/

/-- The proper faces. -/
def boundary (r : ℕ) (k : Fin N → SimplexCategory) : LowerSet (Face r k) where
  carrier := {G | G ≠ topFace r k}
  lower' _ _ hle h e := h (le_antisymm (le_topFace _) (e ▸ hle))

/-- The faces which miss an end in some direction or a label. -/
def hullBoundary (r : ℕ) (k : Fin N → SimplexCategory) : LowerSet (Face r k) where
  carrier := {G | ¬((∀ i, 0 ∈ G.1 i ∧ Fin.last (k i).len ∈ G.1 i) ∧ G.2 = Finset.univ)}
  lower' _ _ hle h e := h ⟨fun i ↦ ⟨hle.1 i (e.1 i).1, hle.1 i (e.1 i).2⟩,
    Finset.eq_univ_of_forall fun β ↦ hle.2 (e.2 ▸ Finset.mem_univ β)⟩

/-- A set of faces is convex when with a face it contains the box spanned by any two choices of
vertices of that face. -/
def IsConvex (s : LowerSet (Face r k)) : Prop :=
  ∀ G ∈ s, ∀ a b : ∀ i, Fin ((k i).len + 1), (∀ i, a i ∈ G.1 i) → (∀ i, b i ∈ G.1 i) →
    ((fun i ↦ Finset.Icc (a i) (b i), G.2) : Face r k) ∈ s

/-- A face is a box when in each direction it contains the vertices between two of its
vertices. -/
def IsBox (G : Face r k) : Prop :=
  ∀ i, ∀ a ∈ G.1 i, ∀ b ∈ G.1 i, Finset.Icc a b ⊆ G.1 i

/-- The box spanned by a face. -/
def hull (G : Face r k) (hG : ∀ i, (G.1 i).Nonempty) : Face r k :=
  (fun i ↦ Finset.Icc ((G.1 i).min' (hG i)) ((G.1 i).max' (hG i)), G.2)

omit v l in
/-- A face is below the box which it spans. -/
theorem le_hull (G : Face r k) (hG : ∀ i, (G.1 i).Nonempty) : G ≤ hull G hG :=
  Prod.le_def.2 ⟨fun i x hx ↦ Finset.mem_Icc.2 ⟨(G.1 i).min'_le x hx, (G.1 i).le_max' x hx⟩,
    le_rfl⟩

omit v l in
/-- The box spanned by a face is a box. -/
theorem isBox_hull (G : Face r k) (hG : ∀ i, (G.1 i).Nonempty) : IsBox (hull G hG) :=
  fun _ _ ha _ hb ↦ Finset.Icc_subset_Icc (Finset.mem_Icc.1 ha).1 (Finset.mem_Icc.1 hb).2

omit v l in
/-- The inclusion of a set of faces in a larger one is local when the boundaries of the faces
added are. -/
theorem isLocal_part_of_boundary {s t : LowerSet (Face r k)} (hle : s ≤ t)
    (h : ∀ G ∈ t, G ∉ s → (∀ i, (G.1 i).Nonempty) →
      IsLocal (part (boundary G.2.card (faceIndex G))).ι) :
    IsLocal (Sub.homOfLE (part_mono hle)) := by
  classical
  generalize hn : (Finset.univ.filter fun G ↦ G ∈ t ∧ G ∉ s).card = c
  induction c using Nat.strong_induction_on generalizing s with
  | _ c ih =>
    by_cases hD : ∃ G ∈ t, G ∉ s
    · obtain ⟨G, ⟨hGt, hGs⟩, hmin⟩ :=
        (Set.toFinite {G | G ∈ t ∧ G ∉ s}).exists_minimal hD
      let s' := s ⊔ LowerSet.Iic G
      have hs' : s' ≤ t := sup_le hle fun H hH ↦ t.lower hH hGt
      have hbelow : ∀ H : Face r k, H ≤ G → H ≠ G → H ∈ s := fun H hH hne ↦ by
        by_contra hHs
        exact hne (le_antisymm hH (hmin ⟨t.lower hH hGt, hHs⟩ hH))
      have h₁ : IsLocal (Sub.homOfLE (part_mono (le_sup_left : s ≤ s'))) := by
        by_cases hne : ∀ i, (G.1 i).Nonempty
        · have htop := embFace_faceVertices G hne
          refine isLocal_part_attach (faceVertices G hne) (faceLabels G) le_sup_left
            (Or.inr htop.le) (fun H hH ↦ hH.imp id fun hH ↦ hH.trans htop.ge) ?_
          suffices pullFaces (faceVertices G hne) (faceLabels G) s = boundary _ _ from
            this ▸ h G hGt hGs hne
          refine SetLike.ext fun H ↦ ⟨fun hH e ↦ hGs ?_, fun hH ↦
            hbelow _ ((embFace_mono _ _ (le_topFace H)).trans htop.le) fun e ↦
              hH (embFace_injective _ _ (e.trans htop.symm))⟩
          rw [← htop, ← e]
          exact hH
        · exact isLocal_homOfLE_part le_sup_left (part_congr fun H hH ↦
            ⟨Or.inl, fun h' ↦ h'.resolve_right fun hle ↦ hne fun i ↦ (hH i).mono (hle.1 i)⟩)
      have h₂ := ih _ ?_ hs' (fun H hH hHs ↦ h H hH fun h' ↦ hHs (Or.inl h')) rfl
      · rw [← Sub.homOfLE_comp (part_mono (le_sup_left : s ≤ s')) (part_mono hs')]
        exact h₁.comp h₂
      · rw [← hn]
        refine Finset.card_lt_card (Finset.ssubset_iff_of_subset (fun H hH ↦ ?_) |>.2
          ⟨G, by simp [hGt, hGs], by simp [s']⟩)
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hH ⊢
        exact ⟨hH.1, fun h' ↦ hH.2 (Or.inl h')⟩
    · push Not at hD
      exact isLocal_homOfLE_part hle (part_congr fun H _ ↦ ⟨fun h' ↦ hle h', hD H⟩)

omit v l in
/-- The inclusion of a convex set of faces in a larger one is local when the faces missing an
end or a label are local in the indices of the boxes added. -/
theorem isLocal_part_of_hullBoundary {s t : LowerSet (Face r k)} (hle : s ≤ t) (hs : IsConvex s)
    (ht : IsConvex t)
    (h : ∀ G ∈ t, G ∉ s → (∀ i, (G.1 i).Nonempty) → IsBox G →
      IsLocal (part (hullBoundary G.2.card (faceIndex G))).ι) :
    IsLocal (Sub.homOfLE (part_mono hle)) := by
  classical
  generalize hn : (Finset.univ.filter fun G ↦ G ∈ t ∧ G ∉ s).card = c
  induction c using Nat.strong_induction_on generalizing s with
  | _ c ih =>
    by_cases hD : ∃ G : Face r k, G ∈ t ∧ G ∉ s ∧ (∀ i, (G.1 i).Nonempty) ∧ IsBox G
    · obtain ⟨G, ⟨hGt, hGs, hne, hG⟩, hmin⟩ := (Set.toFinite {G | (G : Face r k) ∈ t ∧ G ∉ s ∧
        (∀ i, (G.1 i).Nonempty) ∧ IsBox G}).exists_minimal hD
      let s' := s ⊔ LowerSet.Iic G
      have hs' : s' ≤ t := sup_le hle fun H hH ↦ t.lower hH hGt
      have hs'c : IsConvex s' := fun H hH a b ha hb ↦
        hH.imp (fun hH ↦ hs H hH a b ha hb) fun hH ↦ Prod.le_def.2
          ⟨fun i ↦ hG i _ (hH.1 i (ha i)) _ (hH.1 i (hb i)), hH.2⟩
      have htop := embFace_faceVertices G hne
      have h₁ : IsLocal (Sub.homOfLE (part_mono (le_sup_left : s ≤ s'))) := by
        refine isLocal_part_attach (faceVertices G hne) (faceLabels G) le_sup_left
          (Or.inr htop.le) (fun H hH ↦ hH.imp id fun hH ↦ hH.trans htop.ge) ?_
        suffices part (pullFaces (faceVertices G hne) (faceLabels G) s) =
            part (hullBoundary _ _) from this ▸ h G hGt hGs hne hG
        refine part_congr fun H hH ↦ ⟨fun hmem e ↦ hGs ?_, fun hmem ↦ ?_⟩
        · refine s.lower (Prod.le_def.2 ⟨fun i x hx ↦ ?_, ?_⟩) (hs _ hmem _ _
            (fun i ↦ Finset.mem_map_of_mem _ (e.1 i).1) fun i ↦
              Finset.mem_map_of_mem _ (e.1 i).2)
          · rw [← htop] at hx
            obtain ⟨j, -, rfl⟩ := Finset.mem_map.1 hx
            exact Finset.mem_Icc.2 ⟨(faceVertices G hne i).monotone (Fin.zero_le j),
              (faceVertices G hne i).monotone (Fin.le_last j)⟩
          · change G.2 ⊆ H.2.map _
            rw [e.2]
            exact (congrArg Prod.snd htop).ge
        · let E := embFace (faceVertices G hne) (faceLabels G) H
          have hE : E ≤ G := (embFace_mono _ _ (le_topFace H)).trans htop.le
          have hEne : ∀ i, (E.1 i).Nonempty := fun i ↦ (hH i).map
          have hE' : hull E hEne ≤ G := Prod.le_def.2
            ⟨fun i ↦ hG i _ (hE.1 i ((E.1 i).min'_mem (hEne i))) _
              (hE.1 i ((E.1 i).max'_mem (hEne i))), hE.2⟩
          refine s.lower (le_hull E hEne) ?_
          by_contra hE's
          have heq : hull E hEne = G := le_antisymm hE' (hmin ⟨t.lower hE' hGt, hE's,
            fun i ↦ (hEne i).mono ((le_hull E hEne).1 i), isBox_hull E hEne⟩ hE')
          refine hmem ⟨fun i ↦ ⟨?_, ?_⟩, ?_⟩
          · obtain ⟨j, hj, hj'⟩ := Finset.mem_map.1 ((E.1 i).min'_mem (hEne i))
            have hle : (E.1 i).min' (hEne i) ≤ faceVertices G hne i 0 :=
              (Finset.mem_Icc.1 (show faceVertices G hne i 0 ∈ (hull E hEne).1 i by
                rw [heq]; exact Finset.orderEmbOfFin_mem _ _ _)).1
            rw [← hj'] at hle
            exact le_antisymm ((faceVertices G hne i).le_iff_le.1 hle) (Fin.zero_le j) ▸ hj
          · obtain ⟨j, hj, hj'⟩ := Finset.mem_map.1 ((E.1 i).max'_mem (hEne i))
            have hle : faceVertices G hne i (Fin.last _) ≤ (E.1 i).max' (hEne i) :=
              (Finset.mem_Icc.1 (show faceVertices G hne i (Fin.last _) ∈ (hull E hEne).1 i by
                rw [heq]; exact Finset.orderEmbOfFin_mem _ _ _)).2
            rw [← hj'] at hle
            exact le_antisymm (Fin.le_last j) ((faceVertices G hne i).le_iff_le.1 hle) ▸ hj
          · refine Finset.map_injective (faceLabels G) ?_
            exact ((congrArg Prod.snd heq).trans (congrArg Prod.snd htop).symm :)
      have h₂ := ih _ ?_ hs' hs'c (fun H hH hHs ↦ h H hH fun h' ↦ hHs (Or.inl h')) rfl
      · rw [← Sub.homOfLE_comp (part_mono (le_sup_left : s ≤ s')) (part_mono hs')]
        exact h₁.comp h₂
      · rw [← hn]
        refine Finset.card_lt_card (Finset.ssubset_iff_of_subset (fun H hH ↦ ?_) |>.2
          ⟨G, by simp [hGt, hGs], by simp [s']⟩)
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hH ⊢
        exact ⟨hH.1, fun h' ↦ hH.2 (Or.inl h')⟩
    · refine isLocal_homOfLE_part hle (part_congr fun H hne ↦ ⟨fun h' ↦ hle h', fun hH ↦ ?_⟩)
      refine s.lower (le_hull H hne) ?_
      by_contra hns
      exact hD ⟨_, ht H hH _ _ (fun i ↦ (H.1 i).min'_mem (hne i))
          fun i ↦ (H.1 i).max'_mem (hne i), hns,
        fun i ↦ (hne i).mono ((le_hull H hne).1 i), isBox_hull H hne⟩

end CobordismLow.Local
