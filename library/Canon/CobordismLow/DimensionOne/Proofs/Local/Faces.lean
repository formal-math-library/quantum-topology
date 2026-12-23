import Canon.CobordismLow.DimensionOne.Proofs.Setting
import Canon.CobordismLow.Structured.Proofs.Local.Faces

/-!
# Faces of the corepresentable diagrams in one direction

In one direction a face of `(⟨r⟩, [k])` is a set of vertices and a set of labels.  Faces, the
subdiagrams which they cut out and inert maps are those of `CobordismLow.Local` read in the only
direction.

## Main definitions

* `CobordismLow.DimensionOne.Face`, `face`: the faces, and the face of a map out of an index.
* `CobordismLow.DimensionOne.toFaces`: a downward closed set of faces as one
  of `CobordismLow.Local`.
* `CobordismLow.DimensionOne.part`: the subdiagram of a downward closed set of faces.
* `CobordismLow.DimensionOne.faceHom`, `faceMap`: inert maps and their maps of diagrams.
* `CobordismLow.DimensionOne.boundary`, `hullBoundary`: the proper faces, and the faces whose
  span or labels are not everything.

## Main results

* `CobordismLow.DimensionOne.isLocal_part_attach`: attaching the maps below a face.
* `CobordismLow.DimensionOne.isLocal_part_of_boundary`: inclusions of sets of faces are local
  when the boundaries of the faces added are.
-/

open CategoryTheory Simplicial Opposite HigherCat

namespace CobordismLow.DimensionOne

open Local

variable {r k p q : ℕ} {d : Index}

/-- A face of `(⟨r⟩, [k])`: a set of vertices and a set of labels. -/
abbrev Face (r k : ℕ) : Type := Finset (Fin (k + 1)) × Finset (Fin r)

/-- The map of vertices of a map out of an index. -/
def vertexMap (f : Index.mk r k ⟶ d) : Fin ((d.2.unop 0).len + 1) →o Fin (k + 1) :=
  Local.vertexMap f 0

/-- The face of a map out of an index. -/
def face (f : Index.mk r k ⟶ d) : Face r k :=
  (Finset.univ.image (vertexMap f), labels f)

/-- The face of a map is not empty of vertices. -/
theorem face_nonempty (f : Index.mk r k ⟶ d) : (face f).1.Nonempty :=
  Finset.univ_nonempty.image _

/-- Faces in the only direction are ordered as their vertices and labels. -/
theorem le_iff_face {G H : Local.Face r fun _ : Fin 1 ↦ SimplexCategory.mk k} :
    G ≤ H ↔ ((G.1 0, G.2) : Face r k) ≤ (H.1 0, H.2) :=
  ⟨fun h ↦ ⟨h.1 0, h.2⟩, fun h ↦ ⟨fun i ↦ Subsingleton.elim 0 i ▸ h.1, h.2⟩⟩

/-- A downward closed set of faces in the only direction. -/
def toFaces (s : LowerSet (Face r k)) :
    LowerSet (Local.Face r fun _ : Fin 1 ↦ SimplexCategory.mk k) where
  carrier := {G | (G.1 0, G.2) ∈ s}
  lower' _ _ hle h := s.lower (le_iff_face.1 hle) h

/-- Larger sets of faces are larger in the only direction. -/
theorem toFaces_mono {s t : LowerSet (Face r k)} (h : s ≤ t) : toFaces s ≤ toFaces t :=
  fun _ hG ↦ h hG

/-- The subdiagram of the maps with face in a downward closed set. -/
def part (s : LowerSet (Face r k)) : Sub (corep (Index.mk r k)) :=
  Local.part (toFaces s)

/-- Larger sets of faces give larger subdiagrams. -/
theorem part_mono {s t : LowerSet (Face r k)} (h : s ≤ t) : part s ≤ part t :=
  Local.part_mono (toFaces_mono h)

/-- Only the faces with vertices matter. -/
theorem part_congr {s t : LowerSet (Face r k)}
    (h : ∀ G : Face r k, G.1.Nonempty → (G ∈ s ↔ G ∈ t)) : part s = part t :=
  Local.part_congr fun G hG ↦ h (G.1 0, G.2) (hG 0)

/-! ### Inert maps -/

/-- The inert map which keeps the vertices in the image of `v` and the labels in that of `l`. -/
noncomputable def faceHom (v : Fin (q + 1) ↪o Fin (k + 1)) (l : Fin p ↪ Fin r) :
    Index.mk r k ⟶ Index.mk p q :=
  Local.faceHom (fun _ ↦ v) l

variable (v : Fin (q + 1) ↪o Fin (k + 1)) (l : Fin p ↪ Fin r)

/-- The face of `(⟨r⟩, [k])` corresponding to a face of the smaller index. -/
def embFace (G : Face p q) : Face r k :=
  (G.1.map v.toEmbedding, G.2.map l)

/-- The face of a composite with an inert map. -/
theorem face_faceHom_comp (g : Index.mk p q ⟶ d) :
    face (faceHom v l ≫ g) = embFace v l (face g) :=
  congrArg (fun G : Local.Face r fun _ : Fin 1 ↦ SimplexCategory.mk k ↦ ((G.1 0, G.2) : Face r k))
    (Local.face_faceHom_comp (fun _ ↦ v) l g)

/-- Composing with an inert map is injective. -/
theorem faceHom_comp_injective {g g' : Index.mk p q ⟶ d}
    (h : faceHom v l ≫ g = faceHom v l ≫ g') : g = g' :=
  Local.faceHom_comp_injective (fun _ ↦ v) l h

/-- The maps which factor through an inert map are those with face below it. -/
theorem exists_faceHom_comp {f : Index.mk r k ⟶ d}
    (h : face f ≤ embFace v l (Finset.univ, Finset.univ)) :
    ∃ g : Index.mk p q ⟶ d, faceHom v l ≫ g = f :=
  Local.exists_faceHom_comp (fun _ ↦ v) l (le_iff_face.2 h)

/-- The map of corepresentable diagrams of an inert map. -/
noncomputable def faceMap : corep (Index.mk p q) ⟶ corep (Index.mk r k) :=
  corepMap (faceHom v l)

/-- A downward closed set of faces pulled back to the smaller index. -/
def pullFaces (s : LowerSet (Face r k)) : LowerSet (Face p q) where
  carrier := {G | embFace v l G ∈ s}
  lower' _ _ hle h := s.lower ⟨Finset.map_subset_map.2 hle.1, Finset.map_subset_map.2 hle.2⟩ h

/-- Membership in the pulled back set of faces. -/
theorem mem_pullFaces {s : LowerSet (Face r k)} {G : Face p q} :
    G ∈ pullFaces v l s ↔ embFace v l G ∈ s :=
  Iff.rfl

/-- Attaching the maps below a face is local when the part already there pulls back to a local
part of the smaller index. -/
theorem isLocal_part_attach {s t : LowerSet (Face r k)} (hle : s ≤ t)
    (htop : embFace v l (Finset.univ, Finset.univ) ∈ t)
    (hcover : ∀ G ∈ t, G ∈ s ∨ G ≤ embFace v l (Finset.univ, Finset.univ))
    (h : IsLocal (part (pullFaces v l s)).ι) : IsLocal (Sub.homOfLE (part_mono hle)) :=
  Local.isLocal_part_attach (fun _ ↦ v) l (toFaces_mono hle) htop
    (fun _ hG ↦ (hcover _ hG).imp id le_iff_face.2) h

/-! ### Boundaries -/

/-- The proper faces. -/
def boundary (r k : ℕ) : LowerSet (Face r k) where
  carrier := {G | G ≠ (Finset.univ, Finset.univ)}
  lower' _ _ hle h e :=
    h (le_antisymm (Prod.le_def.2 ⟨Finset.subset_univ _, Finset.subset_univ _⟩) (e ▸ hle))

/-- The faces which miss an end or a label. -/
def hullBoundary (r k : ℕ) : LowerSet (Face r k) where
  carrier := {G | ¬(0 ∈ G.1 ∧ Fin.last k ∈ G.1 ∧ G.2 = Finset.univ)}
  lower' _ _ hle h e := h ⟨hle.1 e.1, hle.1 e.2.1,
    Finset.eq_univ_of_forall fun β ↦ hle.2 (e.2.2 ▸ Finset.mem_univ β)⟩

/-- Membership in the boundary. -/
theorem mem_boundary {G : Face r k} : G ∈ boundary r k ↔ G ≠ (Finset.univ, Finset.univ) :=
  Iff.rfl

/-- The proper faces in the only direction. -/
theorem toFaces_boundary (r k : ℕ) :
    toFaces (boundary r k) = Local.boundary r fun _ ↦ SimplexCategory.mk k :=
  SetLike.ext fun G ↦ not_congr
    ⟨fun e ↦ le_antisymm (le_topFace G) (le_iff_face.2 e.ge), fun e ↦ e ▸ rfl⟩

/-- A set of faces is convex when with a face it contains the vertices between two of its
vertices. -/
def IsConvex (s : LowerSet (Face r k)) : Prop :=
  ∀ G ∈ s, ∀ a ∈ G.1, ∀ b ∈ G.1, ((Finset.Icc a b, G.2) : Face r k) ∈ s

omit v l in
/-- The inclusion of a set of faces in a larger one is local when the boundaries of the faces
added are. -/
theorem isLocal_part_of_boundary {s t : LowerSet (Face r k)} (hle : s ≤ t)
    (h : ∀ G ∈ t, G ∉ s → G.1.Nonempty →
      IsLocal (part (boundary G.2.card (G.1.card - 1))).ι) :
    IsLocal (Sub.homOfLE (part_mono hle)) :=
  Local.isLocal_part_of_boundary (toFaces_mono hle) fun G hG hGs hne ↦ by
    have e : faceIndex G = fun _ ↦ SimplexCategory.mk ((G.1 0).card - 1) :=
      funext fun i ↦ by rw [Subsingleton.elim i 0]; rfl
    rw [e, ← toFaces_boundary]
    exact h (G.1 0, G.2) hG hGs (hne 0)

end CobordismLow.DimensionOne
