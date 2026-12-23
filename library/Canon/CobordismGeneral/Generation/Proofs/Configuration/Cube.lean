import Canon.CobordismGeneral.Values.Proofs.Targets.FixFirst
import Canon.CobordismLow.Structured.Proofs.Local.Corepresentable

/-!
# Faces of a cube times a shape in the last two directions

An index in two directions, with one interval in each of `j` further directions in front, has as
faces the pairs of a face of the cube and one of the index. A set of faces of the index gives the
faces over it, and a pair of sets the relative one: the faces over the smaller together with those
over the larger which miss an end of the cube. Inert maps of the index extend by all vertices of
the cube, and pulling back along them commutes with both constructions. So attaching in two
directions along a box gives attaching along the cube times the box.

## Main definitions

* `CobordismGeneral.Generation.prefixIndex`, `lastFace`, `prefixVertices`.
* `CobordismGeneral.Generation.cubeFaces`, `cubeEnds`, `cubeWith`.

## Main results

* `CobordismGeneral.Generation.isLocal_cubeWith`: attaching the cube times a local box is local.
* `CobordismGeneral.Generation.exists_isPushout_cubeWith`: attaching the cube times a box is a
  cobase change of the boundary of the whole.
-/

open CategoryTheory Simplicial Opposite HigherCat
open CobordismLow CobordismLow.Local
open CobordismGeneral.Values (consIndex)

namespace CobordismGeneral.Generation

variable {r l : ℕ} {p q : Fin 2 → SimplexCategory}

/-- An index in two directions with one interval in each of `j` directions in front. -/
abbrev prefixIndex : (j : ℕ) → (Fin 2 → SimplexCategory) → Fin (j + 2) → SimplexCategory
  | 0, p => p
  | j + 1, p => (consIndex (.mk 1) (j + 2)).obj (prefixIndex j p)

/-- The part of a face in the last two directions. -/
def lastFace : (j : ℕ) → Face r (prefixIndex j p) → Face r p
  | 0, G => G
  | j + 1, G => lastFace j (fun i ↦ G.1 i.succ, G.2)

/-- The part in the last two directions is monotone. -/
theorem lastFace_mono : ∀ (j : ℕ) {G H : Face r (prefixIndex j p)}, G ≤ H →
    lastFace j G ≤ lastFace j H
  | 0, _, _, h => h
  | j + 1, _, _, h => lastFace_mono j (Prod.le_def.2 ⟨fun i ↦ h.1 i.succ, h.2⟩)

/-- The labels of a face are those of its part in the last two directions. -/
theorem lastFace_snd : ∀ (j : ℕ) (G : Face r (prefixIndex j p)), (lastFace j G).2 = G.2
  | 0, _ => rfl
  | j + 1, _ => lastFace_snd j _

/-- The faces over a set of faces of the last two directions. -/
def cubeFaces (j : ℕ) (s : LowerSet (Face r p)) : LowerSet (Face r (prefixIndex j p)) where
  carrier := {G | lastFace j G ∈ s}
  lower' _ _ hle h := s.lower (lastFace_mono j hle) h

/-- Membership in the faces over a set. -/
theorem mem_cubeFaces {j : ℕ} {s : LowerSet (Face r p)} {G : Face r (prefixIndex j p)} :
    G ∈ cubeFaces j s ↔ lastFace j G ∈ s :=
  Iff.rfl

/-- The faces over a larger set are more. -/
theorem cubeFaces_mono (j : ℕ) {s t : LowerSet (Face r p)} (h : s ≤ t) :
    cubeFaces j s ≤ cubeFaces j t :=
  fun _ hG ↦ h hG

/-- The faces which miss an end of the cube. -/
def cubeEnds : (j : ℕ) → (p : Fin 2 → SimplexCategory) → LowerSet (Face r (prefixIndex j p))
  | 0, _ => ⊥
  | j + 1, p =>
    { carrier := {G | ¬((0 : Fin 2) ∈ G.1 0 ∧ (1 : Fin 2) ∈ G.1 0) ∨
        ((fun i ↦ G.1 i.succ, G.2) : Face r (prefixIndex j p)) ∈ cubeEnds j p}
      lower' := fun _ _ hle h ↦ h.imp (mt fun e ↦ ⟨hle.1 0 e.1, hle.1 0 e.2⟩) fun h ↦
        (cubeEnds j p).lower (Prod.le_def.2 ⟨fun i ↦ hle.1 i.succ, hle.2⟩) h }

/-- The faces over `s`, and those over `t` which miss an end of the cube. -/
def cubeWith (j : ℕ) (t s : LowerSet (Face r p)) : LowerSet (Face r (prefixIndex j p)) :=
  cubeFaces j t ⊓ (cubeFaces j s ⊔ cubeEnds j p)

/-- Membership in the relative faces. -/
theorem mem_cubeWith {j : ℕ} {t s : LowerSet (Face r p)} {G : Face r (prefixIndex j p)} :
    G ∈ cubeWith j t s ↔ lastFace j G ∈ t ∧ (lastFace j G ∈ s ∨ G ∈ cubeEnds j p) :=
  Iff.rfl

/-- Without cube the relative faces are the smaller set. -/
theorem cubeWith_zero {t s : LowerSet (Face r p)} (h : s ≤ t) : cubeWith 0 t s = s :=
  SetLike.ext fun G ↦ (mem_cubeWith (G := G)).trans
    ⟨fun hG ↦ hG.2.resolve_right id, fun hG ↦ ⟨h hG, Or.inl hG⟩⟩

/-- The relative faces of a set with itself are the faces over it. -/
theorem cubeWith_self (j : ℕ) (t : LowerSet (Face r p)) : cubeWith j t t = cubeFaces j t :=
  le_antisymm inf_le_left fun _ hG ↦ ⟨hG, Or.inl hG⟩

/-- The relative faces lie over the larger set. -/
theorem cubeWith_le (j : ℕ) (t s : LowerSet (Face r p)) : cubeWith j t s ≤ cubeFaces j t :=
  inf_le_left

/-- The relative faces grow with the smaller set. -/
theorem cubeWith_mono (j : ℕ) {t s s' : LowerSet (Face r p)} (h : s ≤ s') :
    cubeWith j t s ≤ cubeWith j t s' :=
  fun _ hG ↦ ⟨hG.1, hG.2.imp_left fun h' ↦ h h'⟩

/-- The faces over the smaller set are relative faces. -/
theorem cubeFaces_le_cubeWith (j : ℕ) {t s : LowerSet (Face r p)} (h : s ≤ t) :
    cubeFaces j s ≤ cubeWith j t s :=
  fun _ hG ↦ ⟨h hG, Or.inl hG⟩

/-- A face misses an end or a label just when its part in the last two directions does or it
misses an end of the cube. -/
theorem mem_hullBoundary_prefixIndex : ∀ {j : ℕ} {G : Face r (prefixIndex j p)},
    G ∈ hullBoundary r (prefixIndex j p) ↔ lastFace j G ∈ hullBoundary r p ∨ G ∈ cubeEnds j p
  | 0, _ => ⟨Or.inl, fun h ↦ h.resolve_right id⟩
  | j + 1, G => by
    have e : G ∈ hullBoundary r (prefixIndex (j + 1) p) ↔
        ¬((0 : Fin 2) ∈ G.1 0 ∧ (1 : Fin 2) ∈ G.1 0) ∨
          ((fun i ↦ G.1 i.succ, G.2) : Face r (prefixIndex j p)) ∈
            hullBoundary r (prefixIndex j p) := by
      change ¬_ ↔ _ ∨ ¬_
      rw [Fin.forall_fin_succ, and_assoc, not_and_or]
      rfl
    rw [e, mem_hullBoundary_prefixIndex]
    exact ⟨fun h ↦ h.elim (fun h ↦ Or.inr (Or.inl h)) (·.imp_right Or.inr),
      fun h ↦ h.elim (fun h ↦ Or.inr (Or.inl h)) (·.imp_right Or.inr)⟩

/-- With one interval in each direction the prefixed index is a cube. -/
theorem prefixIndex_const : ∀ j : ℕ,
    prefixIndex j (fun _ ↦ SimplexCategory.mk 1) = fun _ : Fin (j + 2) ↦ SimplexCategory.mk 1
  | 0 => rfl
  | j + 1 => funext (Fin.cases rfl fun i ↦ congrFun (prefixIndex_const j) i)

/-! ### Inert maps -/

/-- An inert map in two directions with all vertices of the cube. -/
def prefixVertices : (j : ℕ) → (∀ i, Fin ((q i).len + 1) ↪o Fin ((p i).len + 1)) →
    ∀ i, Fin ((prefixIndex j q i).len + 1) ↪o Fin ((prefixIndex j p i).len + 1)
  | 0, v => v
  | j + 1, v => Fin.cases (OrderIso.refl (Fin 2)).toOrderEmbedding (prefixVertices j v)

/-- The cube times a box, with one interval in each direction. -/
def cubeBox : (j : ℕ) → (∀ i, Fin 2 ↪o Fin ((p i).len + 1)) →
    ∀ i : Fin (j + 2), Fin 2 ↪o Fin ((prefixIndex j p i).len + 1)
  | 0, v => v
  | j + 1, v => Fin.cases (OrderIso.refl (Fin 2)).toOrderEmbedding (cubeBox j v)

/-- The cube times a box is the box extended by all vertices of the cube. -/
theorem cubeBox_heq : ∀ (j : ℕ) (v : ∀ i, Fin 2 ↪o Fin ((p i).len + 1)) (i : Fin (j + 2)),
    HEq (cubeBox j v i) (prefixVertices j (q := fun _ ↦ SimplexCategory.mk 1) v i)
  | 0, _, _ => HEq.rfl
  | j + 1, v, i => by
    induction i using Fin.cases with
    | zero => exact HEq.rfl
    | succ i => exact cubeBox_heq j v i

variable (v : ∀ i, Fin ((q i).len + 1) ↪o Fin ((p i).len + 1)) (e : Fin l ↪ Fin r)

/-- The last two directions of the image of a face. -/
theorem lastFace_embFace : ∀ (j : ℕ) (G : Face l (prefixIndex j q)),
    lastFace j (embFace (prefixVertices j v) e G) = embFace v e (lastFace j G)
  | 0, _ => rfl
  | j + 1, G => lastFace_embFace j (fun i ↦ G.1 i.succ, G.2)

/-- The ends of the cube are kept. -/
theorem embFace_mem_cubeEnds : ∀ {j : ℕ} {G : Face l (prefixIndex j q)},
    embFace (prefixVertices j v) e G ∈ cubeEnds j p ↔ G ∈ cubeEnds j q
  | 0, _ => Iff.rfl
  | j + 1, G => by
    refine or_congr (not_congr ?_) (embFace_mem_cubeEnds (G := (fun i ↦ G.1 i.succ, G.2)))
    change (0 : Fin 2) ∈ (G.1 0).map (OrderIso.refl (Fin 2)).toOrderEmbedding.toEmbedding ∧
      (1 : Fin 2) ∈ (G.1 0).map (OrderIso.refl (Fin 2)).toOrderEmbedding.toEmbedding ↔ _
    exact and_congr (Finset.mem_map.trans ⟨fun ⟨_, hx, e⟩ ↦ e ▸ hx, fun h ↦ ⟨0, h, rfl⟩⟩)
      (Finset.mem_map.trans ⟨fun ⟨_, hx, e⟩ ↦ e ▸ hx, fun h ↦ ⟨1, h, rfl⟩⟩)

/-- Relative faces pull back to relative faces. -/
theorem pullFaces_cubeWith (j : ℕ) (t s : LowerSet (Face r p)) :
    pullFaces (prefixVertices j v) e (cubeWith j t s) =
      cubeWith j (pullFaces v e t) (pullFaces v e s) :=
  SetLike.ext fun G ↦ by
    rw [mem_pullFaces, mem_cubeWith, mem_cubeWith, mem_pullFaces, mem_pullFaces,
      lastFace_embFace, embFace_mem_cubeEnds]

/-- A face with last part below a box lies below the cube times the box. -/
theorem le_embFace_prefixVertices : ∀ {j : ℕ} {G : Face r (prefixIndex j p)},
    lastFace j G ≤ embFace v e (topFace l q) →
      G ≤ embFace (prefixVertices j v) e (topFace l (prefixIndex j q))
  | 0, _, h => h
  | j + 1, G, h => by
    have ih := le_embFace_prefixVertices (G := (fun i ↦ G.1 i.succ, G.2)) h
    refine Prod.le_def.2 ⟨fun i ↦ ?_, ih.2⟩
    induction i using Fin.cases with
    | zero => exact fun x _ ↦ Finset.mem_map.2 ⟨x, Finset.mem_univ _, rfl⟩
    | succ i => exact ih.1 i

section Attach

variable {j : ℕ} {t s s' : LowerSet (Face r p)}
  (hs't : s' ≤ t) (htop : embFace v e (topFace l q) ∈ s')

include hs't htop in
/-- The cube times a box of the larger set is among the relative faces. -/
theorem embFace_prefixVertices_mem (G : Face l (prefixIndex j q)) :
    embFace (prefixVertices j v) e G ∈ cubeWith j t s' := by
  have h : lastFace j (embFace (prefixVertices j v) e G) ∈ s' := by
    rw [lastFace_embFace]
    exact s'.lower (embFace_mono v e (le_topFace _)) htop
  exact ⟨hs't h, Or.inl h⟩

variable (hpull : pullFaces v e s = hullBoundary l q)

include hs't htop hpull in
/-- The boundary of the cube times a box is what is already there. -/
theorem pullFaces_cubeWith_eq :
    pullFaces (prefixVertices j v) e (cubeWith j t s) = hullBoundary l (prefixIndex j q) := by
  rw [pullFaces_cubeWith, hpull]
  refine SetLike.ext fun G ↦ ?_
  rw [mem_cubeWith, mem_hullBoundary_prefixIndex]
  exact and_iff_right (mem_pullFaces v e |>.2 (hs't (s'.lower (embFace_mono v e (le_topFace _))
    htop)))

variable (hcover : ∀ G ∈ s', G ∈ s ∨ G ≤ embFace v e (topFace l q))

include hcover in
/-- A relative face is old or below the cube times the box. -/
theorem cubeWith_cover (G : Face r (prefixIndex j p)) (hG : G ∈ cubeWith j t s') :
    G ∈ cubeWith j t s ∨ G ≤ embFace (prefixVertices j v) e (topFace l (prefixIndex j q)) := by
  rcases hG.2 with h | h
  · exact (hcover _ h).imp (fun h' ↦ ⟨hG.1, Or.inl h'⟩) (le_embFace_prefixVertices v e)
  · exact Or.inl ⟨hG.1, Or.inr h⟩

variable (hs : s ≤ s')

include hs't htop hpull hcover in
/-- **Attaching the cube times a box is local** when the box has a direction of two intervals. -/
theorem isLocal_cubeWith (hq : IsLocal (part (hullBoundary l (prefixIndex j q))).ι) :
    IsLocal (Sub.homOfLE (part_mono (cubeWith_mono j (t := t) hs))) :=
  isLocal_part_attach (prefixVertices j v) e (cubeWith_mono j hs)
    (embFace_prefixVertices_mem v e hs't htop _) (cubeWith_cover v e hcover)
    (by rwa [pullFaces_cubeWith_eq v e hs't htop hpull])

include hs't htop hpull hcover in
/-- **Attaching the cube times a box** is a cobase change of the boundary of the whole. -/
theorem exists_isPushout_cubeWith :
    ∃ (w : (part (hullBoundary l (prefixIndex j q))).toDiagram ⟶
        (part (cubeWith j t s)).toDiagram)
      (c : corep (Index.mk l (prefixIndex j q)) ⟶ (part (cubeWith j t s')).toDiagram),
      w ≫ (part (cubeWith j t s)).ι =
          (part (hullBoundary l (prefixIndex j q))).ι ≫ faceMap (prefixVertices j v) e ∧
        c ≫ (part (cubeWith j t s')).ι = faceMap (prefixVertices j v) e ∧
        IsPushout w (part (hullBoundary l (prefixIndex j q))).ι
          (Sub.homOfLE (part_mono (cubeWith_mono j hs))) c := by
  have hmem : ∀ {d : Index (j + 2)} {n : SimplexCategoryᵒᵖ}
      (z : ((corep (Index.mk l (prefixIndex j q))).obj d).obj n),
      (part (cubeWith j t s')).Mem (((faceMap (prefixVertices j v) e).app d).app n z) :=
    fun {d _} z ↦ (congrArg (· ∈ cubeWith j t s')
      (face_faceHom_comp (d := d) (prefixVertices j v) e z)).mpr
        (embFace_prefixVertices_mem v e hs't htop _)
  have sq := Sub.isPushout_attach (faceMap (prefixVertices j v) e)
    (part_mono (cubeWith_mono j (t := t) hs)) hmem
    (fun {d _} z hz ↦ (cubeWith_cover v e hcover _ hz).imp id fun h ↦
      exists_faceHom_comp (d := d) _ e h)
    (fun {d _} y y' _ _ h ↦ faceHom_comp_injective (d := d) _ e h)
  have key : ∀ (U : Sub (corep (Index.mk l (prefixIndex j q))))
      (_ : U = part (hullBoundary l (prefixIndex j q)))
      (w : U.toDiagram ⟶ (part (cubeWith j t s)).toDiagram) {c},
      w ≫ (part (cubeWith j t s)).ι = U.ι ≫ faceMap (prefixVertices j v) e →
      c ≫ (part (cubeWith j t s')).ι = faceMap (prefixVertices j v) e →
      IsPushout w U.ι (Sub.homOfLE (part_mono (cubeWith_mono j hs))) c →
      ∃ (w' : (part (hullBoundary l (prefixIndex j q))).toDiagram ⟶
          (part (cubeWith j t s)).toDiagram)
        (c : corep (Index.mk l (prefixIndex j q)) ⟶ (part (cubeWith j t s')).toDiagram),
        w' ≫ (part (cubeWith j t s)).ι =
            (part (hullBoundary l (prefixIndex j q))).ι ≫ faceMap (prefixVertices j v) e ∧
          c ≫ (part (cubeWith j t s')).ι = faceMap (prefixVertices j v) e ∧
          IsPushout w' (part (hullBoundary l (prefixIndex j q))).ι
            (Sub.homOfLE (part_mono (cubeWith_mono j hs))) c := by
    rintro U rfl w c hw hc hsq
    exact ⟨w, c, hw, hc, hsq⟩
  exact key _ (by rw [preimage_part, pullFaces_cubeWith_eq v e hs't htop hpull]) _
    (Sub.lift_ι _ _ _) (Sub.lift_ι _ _ _) sq

end Attach

/-- **Attaching the cube times a box with one interval in each direction** is a cobase change of
the boundary of the cube. -/
theorem exists_isPushout_cubeBox (v : ∀ i, Fin 2 ↪o Fin ((p i).len + 1)) (e : Fin l ↪ Fin r)
    {j : ℕ} {t s s' : LowerSet (Face r p)} (hs't : s' ≤ t) (hs : s ≤ s')
    (htop : embFace (q := fun _ ↦ SimplexCategory.mk 1) v e (topFace l _) ∈ s')
    (hpull : pullFaces (q := fun _ ↦ SimplexCategory.mk 1) v e s = hullBoundary l _)
    (hcover : ∀ G ∈ s',
      G ∈ s ∨ G ≤ embFace (q := fun _ ↦ SimplexCategory.mk 1) v e (topFace l _)) :
    ∃ (w : (part (hullBoundary l fun _ : Fin (j + 2) ↦ SimplexCategory.mk 1)).toDiagram ⟶
        (part (cubeWith j t s)).toDiagram)
      (c : corep (Index.mk l fun _ : Fin (j + 2) ↦ SimplexCategory.mk 1) ⟶
        (part (cubeWith j t s')).toDiagram),
      w ≫ (part (cubeWith j t s)).ι =
          (part (hullBoundary l fun _ : Fin (j + 2) ↦ SimplexCategory.mk 1)).ι ≫
            faceMap (cubeBox j v) e ∧
        c ≫ (part (cubeWith j t s')).ι = faceMap (cubeBox j v) e ∧
        IsPushout w (part (hullBoundary l fun _ : Fin (j + 2) ↦ SimplexCategory.mk 1)).ι
          (Sub.homOfLE (part_mono (cubeWith_mono j hs))) c := by
  have key : ∀ (k : Fin (j + 2) → SimplexCategory) (_ : prefixIndex j (fun _ ↦ .mk 1) = k)
      (u : ∀ i, Fin ((k i).len + 1) ↪o Fin ((prefixIndex j p i).len + 1))
      (_ : ∀ i, HEq (u i) (prefixVertices j (q := fun _ ↦ SimplexCategory.mk 1) v i)),
      ∃ (w : (part (hullBoundary l k)).toDiagram ⟶ (part (cubeWith j t s)).toDiagram)
        (c : corep (Index.mk l k) ⟶ (part (cubeWith j t s')).toDiagram),
        w ≫ (part (cubeWith j t s)).ι = (part (hullBoundary l k)).ι ≫ faceMap u e ∧
          c ≫ (part (cubeWith j t s')).ι = faceMap u e ∧
          IsPushout w (part (hullBoundary l k)).ι
            (Sub.homOfLE (part_mono (cubeWith_mono j hs))) c := by
    rintro k rfl u hu
    obtain rfl : u = prefixVertices j v := funext fun i ↦ eq_of_heq (hu i)
    exact exists_isPushout_cubeWith v e hs't htop hpull hcover hs
  exact key _ (prefixIndex_const j) (cubeBox j v) (cubeBox_heq j v)

end CobordismGeneral.Generation
