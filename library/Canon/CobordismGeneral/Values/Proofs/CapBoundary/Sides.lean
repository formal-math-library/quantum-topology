import Canon.CobordismGeneral.Generation.Proofs.Models.ProfileMap
import Canon.CobordismGeneral.Values.Proofs.CapBoundary.CutSphere

/-!
# The sides of the cap in the sliced bordisms

A vertex empty at the ends gives a map of the sides of the corner times the cube into the sliced
bordisms; the cut sphere gives the sides of the cap.  A map with values in a subdiagram lifts into
it.  On the left part the labelled faces on top which are not at an end have row up to the middle.

## Main definitions

* `CobordismGeneral.Values.liftForget`: the lift into a subdiagram.
* `CobordismGeneral.Values.vertexSides`: the map of the sides given by a vertex.
* `CobordismGeneral.Values.capSides`: that of the cut sphere.

## Main results

* `CobordismGeneral.Values.cutMaps_row_le`: the row of the faces of the left part.
* `CobordismGeneral.Values.mem_overlapSub_of_mem_halfSub`: both halves give the overlap.
-/

open CategoryTheory Simplicial Opposite Set Canon.Bordism HigherCat
open CobordismLow (Local.Index Local.Face Local.Diagram Local.Sub Local.Sub.homOfLE)
open CobordismLow.Local (face part part_mono pairIndex pairCorner cornerSides cornerSides_le
  cornerLeft cornerLeft_le)
open CobordismLow.Opens (fieldBord value valueSub)
open CobordismGeneral.Slices (forgetLast slicedType)
open CobordismGeneral.Generation (cubePairIndex cubeWith cubeWith_mono lastFace)

noncomputable section

namespace CobordismGeneral.Values

variable {n : ℕ}

section Lift

variable {N : ℕ} {W : Local.Diagram (N + 1)} {F : Local.Diagram N}

/-- A map into a diagram read in one direction more with values in a subdiagram, into it. -/
def liftForget (f : W ⟶ forgetLast N ⋙ F) (s : Local.Sub F)
    (h : ∀ {d : Local.Index (N + 1)} {l : SimplexCategoryᵒᵖ} (z : (W.obj d).obj l),
      s.Mem ((f.app d).app l z)) : W ⟶ forgetLast N ⋙ s.toDiagram where
  app d :=
    { app := fun l ↦ ↾fun z ↦ ⟨(f.app d).app l z, h z⟩
      naturality := fun _ _ g ↦ ConcreteCategory.hom_ext _ _ fun z ↦
        Subtype.ext (NatTrans.naturality_apply (f.app d) g z) }
  naturality _ _ a := SSet.hom_ext fun l ↦ ConcreteCategory.hom_ext _ _ fun z ↦
    Subtype.ext (ConcreteCategory.congr_hom (NatTrans.congr_app (f.naturality a) l) z)

/-- The lift followed by the inclusion is the map. -/
theorem liftForget_ι (f : W ⟶ forgetLast N ⋙ F) (s : Local.Sub F)
    (h : ∀ {d : Local.Index (N + 1)} {l : SimplexCategoryᵒᵖ} (z : (W.obj d).obj l),
      s.Mem ((f.app d).app l z)) :
    liftForget f s h ≫ Functor.whiskerLeft (forgetLast N) s.ι = f :=
  rfl

end Lift

/-- **The sides given by a vertex empty at the ends.** -/
def vertexSides {x : ((forgetLast (n + 1) ⋙ fieldBord (slicedType (n + 1))).obj
      (Local.Index.mk 1 (cubeCutIndex n))) _⦋0⦌}
    (hx : IsEmptyAtEnds (SSet.const x : (Δ[0] : SSet.{0}) ⟶ _)) :
    (part (cubeWith n pairCorner cornerSides)).toDiagram ⟶
      forgetLast (n + 1) ⋙ fieldBord (slicedType (n + 1)) :=
  Local.Sub.homOfLE (part_mono (cubeWith_mono n cornerSides_le)) ≫ cubeSidesAt hx

/-- **The sides of the cap in the sliced bordisms.** -/
def capSides (n : ℕ) :
    (part (cubeWith n pairCorner cornerSides)).toDiagram ⟶
      forgetLast (n + 1) ⋙ fieldBord (slicedType (n + 1)) :=
  vertexSides (isEmptyAtEnds_cutSphere (n := n))

variable {d : Local.Index (n + 2)}

/-- A label missing from a face is sent nowhere. -/
theorem toFun_eq_none_of_notMem {N : ℕ} {k : Fin N → SimplexCategory} {e : Local.Index N}
    {f : Local.Index.mk 1 k ⟶ e} (h : (0 : Fin 1) ∉ (face f).2) (γ) :
    (Bridge.toCanonGamma.map f.1).toFun γ = none := by
  obtain rfl : γ = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
  exact Option.not_isSome_iff_eq_none.1 fun hs ↦
    h ((Generation.isSome_colour_iff _).1 hs)

/-- Forgetting the label leaves none. -/
theorem notMem_face_unlabel_comp {N : ℕ} {k : Fin N → SimplexCategory} {e : Local.Index N}
    (z : Local.Index.mk 1 k ⟶ e) : (0 : Fin 1) ∉ (face (unlabel k ≫ z)).2 := fun h ↦ by
  have := (Generation.isSome_colour_iff _).2 h
  rw [Generation.colour_comp (unlabel k) z] at this
  rw [show Generation.colour (unlabel k) = none from rfl] at this
  exact absurd this Bool.false_ne_true

/-- Reading the top keeps the labels. -/
theorem mem_face_cubeClip_comp {z : Local.Index.mk 1 (cubePairIndex n) ⟶ d}
    (h : (0 : Fin 1) ∈ (face (cubeClip n ≫ z)).2) : (0 : Fin 1) ∈ (face z).2 := by
  have := (Generation.isSome_colour_iff _).2 h
  rw [Generation.colour_comp (cubeClip n) z] at this
  exact (Generation.isSome_colour_iff _).1 this

/-- The vertex of the cut under a vertex of the row. -/
abbrev clipRow (y : Fin 4) : ℕ :=
  (CobordismLow.Slices.clipTop.2.unop 0).toOrderHom y

/-- The vertices of the row in the last two directions are those of the direction of the cut. -/
theorem exists_lastFace_row {G : Local.Face 1 (cubePairIndex n)} {x}
    (hx : x ∈ G.1 (cutDir n)) : ∃ y ∈ (lastFace n G).1 0,
      ((prefixMap (fun i ↦ CobordismLow.Slices.clipTop.2.unop i) n (cutDir n)).toOrderHom x :
        ℕ) = clipRow y := by
  induction n with
  | zero => exact ⟨x, hx, rfl⟩
  | succ n ih => exact ih (G := (fun i ↦ G.1 i.succ, G.2)) hx

/-- The row of a face read from the top, given by the row of the face. -/
theorem exists_cutMaps_row {z : Local.Index.mk 1 (cubePairIndex n) ⟶ d}
    (x : Fin ((d.2.unop (Fin.last n).castSucc).len + 1)) :
    ∃ y ∈ (lastFace n (face z)).1 0, (cutMaps (cubeClip n ≫ z) (Fin.last n) x : ℕ) = clipRow y := by
  obtain ⟨y, hy, e⟩ := exists_lastFace_row (G := face z)
    (Finset.mem_image_of_mem (CobordismLow.Local.vertexMap z (cutDir n)) (Finset.mem_univ x))
  exact ⟨y, hy, (cutMaps_cubeClip z _ x).trans e⟩

/-- A labelled face on top of the left part which is not at an end has row below the middle. -/
theorem cutMaps_row_le {z : Local.Index.mk 1 (cubePairIndex n) ⟶ d}
    (hz : face z ∈ cubeWith n pairCorner cornerLeft) (htop : IsTopFace n (face z))
    (hend : ¬ IsEndFace n (face z)) (hl : (0 : Fin 1) ∈ (face z).2)
    (x : Fin ((d.2.unop (Fin.last n).castSucc).len + 1)) :
    (cutMaps (cubeClip n ≫ z) (Fin.last n) x : ℕ) ≤ 1 := by
  obtain ⟨⟨⟨hrow, -⟩, -⟩, h⟩ := hz
  obtain ⟨⟨-, h13⟩, h23⟩ := h.resolve_right fun h ↦ hend (isEndFace_of_mem_cubeEnds h)
  rw [← Generation.lastFace_snd] at hl
  obtain ⟨w, hw⟩ := lastFace_nonempty (CobordismLow.Local.face_nonempty z) 1
  have hone : (1 : Fin 3) ∈ (lastFace n (face z)).1 1 := htop w hw ▸ hw
  have three : ∀ v : Fin 4, v ∈ ({1, 2, 3} : Finset (Fin 4)) → v = 1 ∨ v = 2 ∨ v = 3 := by decide
  obtain ⟨y, hy, e⟩ := exists_cutMaps_row (z := z) x
  rw [e]
  rcases three y (hrow hy) with rfl | rfl | rfl
  · decide
  · decide
  · refine absurd (isEndFace_of_lastFace (Or.inr fun v hv ↦ Finset.mem_singleton.2 ?_)) hend
    rcases three v (hrow hv) with rfl | rfl | rfl
    · exact absurd ⟨hl, Finset.insert_subset hv (Finset.singleton_subset_iff.2 hy),
        Finset.singleton_subset_iff.2 hone⟩ h13
    · exact absurd ⟨hl, Finset.insert_subset hv (Finset.singleton_subset_iff.2 hy),
        Finset.singleton_subset_iff.2 hone⟩ h23
    · rfl

/-- A family with values in both halves has them in the overlap. -/
theorem mem_overlapSub_of_mem_halfSub {e : Local.Index (n + 1)} {l : SimplexCategoryᵒᵖ}
    {σ : ((fieldBord (slicedType (n + 1))).obj e).obj l} (h : (halfSub n (-1)).Mem σ)
    (h' : (halfSub n 1).Mem σ) : (overlapSub n).Mem σ := fun p ↦
  halfTimes_inter.subset ⟨h p, h' p⟩

end CobordismGeneral.Values
